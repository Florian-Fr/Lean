module

import TopComb.AdditiveInvariant.PointedClassesLie.AddedBasePoints
import TopComb.AdditiveInvariant.PointedClassesLie.BalancedTheory
import TopComb.AdditiveInvariant.PointedClassesLie.BoundedComplexes
import TopComb.AdditiveInvariant.PointedClassesLie.ComponentClass
import TopComb.AdditiveInvariant.PointedClassesLie.DeltaGeneratedComplexes
import TopComb.AdditiveInvariant.PointedClassesLie.DiskAttachment
import TopComb.AdditiveInvariant.PointedClassesLie.FixedInduced
import TopComb.AdditiveInvariant.PointedClassesLie.FreeClassLie
import TopComb.AdditiveInvariant.PointedClassesLie.FreeOrbitSpheres
import TopComb.AdditiveInvariant.PointedClassesLie.HomotopyCoequalizer
import TopComb.AdditiveInvariant.PointedClassesLie.InflatedOrbits
import TopComb.AdditiveInvariant.PointedClassesLie.IteratedSuspension
import TopComb.AdditiveInvariant.PointedClassesLie.OrbitClasses
import TopComb.AdditiveInvariant.PointedClassesLie.OrbitComparison
import TopComb.AdditiveInvariant.PointedClassesLie.OrbitConnectivity
import TopComb.AdditiveInvariant.PointedClassesLie.OrbitFiniteness
import TopComb.AdditiveInvariant.PointedClassesLie.OrbitHomology
import TopComb.AdditiveInvariant.PointedClassesLie.OrbitSpaceFiniteness
import TopComb.AdditiveInvariant.PointedClassesLie.OrbitSpaceFunctor
import TopComb.AdditiveInvariant.PointedClassesLie.OrbitTypeClass
import TopComb.AdditiveInvariant.PointedClassesLie.ProductDomination
import TopComb.AdditiveInvariant.PointedClassesLie.RelativeOrbits
import TopComb.AdditiveInvariant.PointedClassesLie.RetractSums
import TopComb.AdditiveInvariant.PointedClassesLie.SmashProducts
import TopComb.AdditiveInvariant.PointedClassesLie.Telescope

/-!
# Axiom audit: `G`-complexes of finite type for compact Lie groups

Declarations of `TopComb/AdditiveInvariant/PointedClassesLie`. Every guarded axiom list is
contained in `[propext, Classical.choice, Quot.sound]`.
-/

/-! ### `AddedBasePoints` -/

/--
info: 'TopComb.IsBoundedFiniteType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBoundedFiniteType

/--
info: 'TopComb.IsBoundedFiniteType.toIsBoundedGComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBoundedFiniteType.toIsBoundedGComplex

/--
info: 'TopComb.IsBoundedFiniteType.finite_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBoundedFiniteType.finite_homology

/--
info: 'TopComb.PointedGSpace.IsFiniteTypeGComplex.isBoundedFiniteType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFiniteTypeGComplex.isBoundedFiniteType

/--
info: 'TopComb.finite_singH_fixedPoints_addBasepoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_singH_fixedPoints_addBasepoint

/--
info: 'TopComb.addBasepointIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.addBasepointIso

/--
info: 'TopComb.IsBoundedFiniteType.isFiniteTypeGSpace_addBasepoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBoundedFiniteType.isFiniteTypeGSpace_addBasepoint

/--
info: 'TopComb.PointedGSpace.basePointPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.basePointPair

/--
info: 'TopComb.PointedGSpace.quotSpaceBasePointIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.quotSpaceBasePointIso

/--
info: 'TopComb.PointedGSpace.homotopyEquivalent_cone_basePointIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.homotopyEquivalent_cone_basePointIncl

/--
info: 'TopComb.PointedGSpace.continuous_plusPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.continuous_plusPair

/--
info: 'TopComb.PointedGSpace.deltaSmashPlusIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.deltaSmashPlusIso

/-! ### `BalancedTheory` -/

/--
info: 'TopComb.BalancedOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BalancedOrbits

/--
info: 'TopComb.BalancedOrbits.mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BalancedOrbits.mk

/--
info: 'TopComb.BalancedOrbits.mk_eq_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BalancedOrbits.mk_eq_mk_iff

/--
info: 'TopComb.BalancedOrbits.mk_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BalancedOrbits.mk_surjective

/--
info: 'TopComb.BalancedOrbits.isOpenQuotientMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BalancedOrbits.isOpenQuotientMap_mk

/--
info: 'TopComb.BalancedOrbits.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BalancedOrbits.map

/--
info: 'TopComb.BalancedOrbits.map_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BalancedOrbits.map_mk

/--
info: 'TopComb.BalancedOrbits.sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BalancedOrbits.sub

/--
info: 'TopComb.BalancedOrbits.mk_mem_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BalancedOrbits.mk_mem_sub

/--
info: 'TopComb.BalancedOrbits.map_subtype_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BalancedOrbits.map_subtype_mem

/--
info: 'TopComb.BalancedOrbits.subHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BalancedOrbits.subHomeomorph

/--
info: 'TopComb.BalancedOrbits.subHomeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BalancedOrbits.subHomeomorph_mk

/--
info: 'TopComb.balancedObj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedObj

/--
info: 'TopComb.balancedObjMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedObjMap

/--
info: 'TopComb.PairPullback.balanced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairPullback.balanced

/--
info: 'TopComb.pairHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairHomology

/--
info: 'TopComb.finite_pairHomology_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_pairHomology_iff

/--
info: 'TopComb.balancedHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedHomology

/--
info: 'TopComb.isFinitelyGenerated_balancedHomology_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFinitelyGenerated_balancedHomology_iff

/--
info: 'TopComb.balancedOrbitsGroupHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedOrbitsGroupHomeomorph

/--
info: 'TopComb.isFinitelyGenerated_balancedHomology_group' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFinitelyGenerated_balancedHomology_group

/-! ### `BoundedComplexes` -/

/--
info: 'TopComb.orbitTypeOf_of_injective' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeOf_of_injective

/--
info: 'TopComb.HoCoeq.cylinderComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.cylinderComplex

/--
info: 'TopComb.HoCoeq.cylinderCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.cylinderCells

/--
info: 'TopComb.HoCoeq.glue_cylinderCells_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.glue_cylinderCells_mem

/--
info: 'TopComb.HoCoeq.gcwComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.gcwComplex

/--
info: 'TopComb.HoCoeq.gcwComplex_skeletonLT_eq_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.gcwComplex_skeletonLT_eq_univ

/--
info: 'TopComb.HoCoeq.range_orbitTypeOf_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.range_orbitTypeOf_subset

/--
info: 'TopComb.IsBoundedGComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBoundedGComplex

/--
info: 'TopComb.IsBoundedGComplex.continuousSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBoundedGComplex.continuousSMul

/--
info: 'TopComb.IsBoundedGComplex.exists_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBoundedGComplex.exists_complex

/--
info: 'TopComb.IsBoundedGComplex.finite_orbitTypeOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBoundedGComplex.finite_orbitTypeOf

/--
info: 'TopComb.IsBoundedlyDominated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBoundedlyDominated

/--
info: 'TopComb.IsBoundedGComplex.isBoundedlyDominated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBoundedGComplex.isBoundedlyDominated

/--
info: 'TopComb.IsBoundedlyDominated.of_dominated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBoundedlyDominated.of_dominated

/--
info: 'TopComb.IsBoundedGComplex.hoCoeq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBoundedGComplex.hoCoeq

/--
info: 'TopComb.IsBoundedlyDominated.hoCoeq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBoundedlyDominated.hoCoeq

/--
info: 'TopComb.IsBoundedGComplex.sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBoundedGComplex.sum

/--
info: 'TopComb.GDominated.sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GDominated.sum

/--
info: 'TopComb.IsBoundedlyDominated.sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBoundedlyDominated.sum

/--
info: 'TopComb.GDominated.sigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GDominated.sigma

/--
info: 'TopComb.IsBoundedGComplex.sigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBoundedGComplex.sigma

/--
info: 'TopComb.IsBoundedlyDominated.sigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBoundedlyDominated.sigma

/-! ### `ComponentClass` -/

/--
info: 'TopComb.finite_singH_of_isFiniteDimRealLieGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_singH_of_isFiniteDimRealLieGroup

/--
info: 'TopComb.finite_components_of_isFiniteDimRealLieGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_components_of_isFiniteDimRealLieGroup

/--
info: 'TopComb.IsFreeFiniteTypeGComplex.component' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFreeFiniteTypeGComplex.component

/--
info: 'TopComb.ConeGroup.componentClassEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.componentClassEquiv

/--
info: 'TopComb.ConeGroup.componentClassEquiv_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.componentClassEquiv_univ

/--
info: 'TopComb.ConeGroup.componentClassEquiv_eulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.componentClassEquiv_eulerChar

/--
info: 'TopComb.ConeGroup.componentClassEquiv_of_concentrated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.componentClassEquiv_of_concentrated

/--
info: 'TopComb.exists_isFreeFiniteTypeGComplex_component' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isFreeFiniteTypeGComplex_component

/-! ### `DeltaGeneratedComplexes` -/

/--
info: 'TopComb.deltaGeneratedSpace_of_isOpen_euclideanSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.deltaGeneratedSpace_of_isOpen_euclideanSpace

/--
info: 'TopComb.IsENR.deltaGeneratedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.deltaGeneratedSpace

/--
info: 'TopologicalGroup.IsFiniteDimRealLieGroup.deltaGeneratedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalGroup.IsFiniteDimRealLieGroup.deltaGeneratedSpace

/--
info: 'TopComb.RelGCWComplex.deltaGeneratedSpace_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.deltaGeneratedSpace_skeletonLT

/--
info: 'TopComb.RelGCWComplex.deltaGeneratedSpace_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.deltaGeneratedSpace_univ

/-! ### `DiskAttachment` -/

/--
info: 'TopComb.FixedDisk.scale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedDisk.scale

/--
info: 'TopComb.FixedDisk.continuous_scale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedDisk.continuous_scale

/--
info: 'TopComb.FixedDisk.scale_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedDisk.scale_one

/--
info: 'TopComb.FixedDisk.scale_scale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedDisk.scale_scale

/--
info: 'TopComb.FixedDisk.scale_eq_scale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedDisk.scale_eq_scale

/--
info: 'TopComb.FixedDisk.stretchFactor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedDisk.stretchFactor

/--
info: 'TopComb.FixedDisk.continuous_stretchFactor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedDisk.continuous_stretchFactor

/--
info: 'TopComb.FixedDisk.stretchFactor_of_radius_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedDisk.stretchFactor_of_radius_eq_one

/--
info: 'TopComb.FixedDisk.stretchFactor_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedDisk.stretchFactor_of_le

/--
info: 'TopComb.FixedDisk.toSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedDisk.toSphere

/--
info: 'TopComb.FixedDisk.continuous_toSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedDisk.continuous_toSphere

/--
info: 'TopComb.FixedDisk.toSphere_of_radius_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedDisk.toSphere_of_radius_eq_one

/--
info: 'TopComb.FixedDisk.scale_toSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedDisk.scale_toSphere

/--
info: 'TopComb.DiskAttachment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskAttachment

/--
info: 'TopComb.DiskAttachment.incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskAttachment.incl

/--
info: 'TopComb.DiskAttachment.char' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskAttachment.char

/--
info: 'TopComb.DiskAttachment.attach' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskAttachment.attach

/--
info: 'TopComb.DiskAttachment.isQuotientMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskAttachment.isQuotientMap

/--
info: 'TopComb.DiskAttachment.char_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskAttachment.char_boundary

/--
info: 'TopComb.DiskAttachment.incl_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskAttachment.incl_injective

/--
info: 'TopComb.DiskAttachment.char_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskAttachment.char_injective

/--
info: 'TopComb.DiskAttachment.char_ne_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskAttachment.char_ne_incl

/--
info: 'TopComb.DiskAttachment.factorsThrough' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskAttachment.factorsThrough

/--
info: 'TopComb.DiskAttachment.exists_desc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskAttachment.exists_desc

/--
info: 'TopComb.DiskAttachment.left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskAttachment.left

/--
info: 'TopComb.DiskAttachment.right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskAttachment.right

/--
info: 'TopComb.DiskAttachment.gDominated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskAttachment.gDominated

/--
info: 'TopComb.DiskAttachment.isBoundedlyDominated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskAttachment.isBoundedlyDominated

/-! ### `FixedInduced` -/

/--
info: 'TopComb.PointedGSpace.finite_orbitTypeOf_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.finite_orbitTypeOf_fixed

/--
info: 'TopComb.PointedGSpace.finite_orbitTypes_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.finite_orbitTypes_fixed

/--
info: 'TopComb.PointedGSpace.IsFiniteTypeGComplex.fixed_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFiniteTypeGComplex.fixed_lie

/--
info: 'TopComb.PointedGSpace.IsFiniteTypeGComplex.induced_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFiniteTypeGComplex.induced_lie

/--
info: 'TopComb.ConeGroup.finiteTypeFixedPointsEquivLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.finiteTypeFixedPointsEquivLie

/--
info: 'TopComb.ConeGroup.finiteTypeFixedPointsEquivLie_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.finiteTypeFixedPointsEquivLie_univ

/-! ### `FreeClassLie` -/

/--
info: 'TopComb.exists_freeClass_cone_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_freeClass_cone_lie

/--
info: 'TopComb.IsFreeFiniteTypeGComplex.susp_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFreeFiniteTypeGComplex.susp_lie

/--
info: 'TopComb.freeClass_susp_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeClass_susp_lie

/--
info: 'TopComb.freeClass_susp_susp_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeClass_susp_susp_lie

/--
info: 'TopComb.exists_freeClass_eq_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_freeClass_eq_lie

/--
info: 'TopComb.IsFreeFiniteTypeGComplex.simplyConnected_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFreeFiniteTypeGComplex.simplyConnected_lie

/--
info: 'TopComb.nonempty_reducedHomology_susp_susp_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_reducedHomology_susp_susp_lie

/--
info: 'TopComb.subsingleton_reducedHomology_susp_susp_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_reducedHomology_susp_susp_lie

/--
info: 'TopComb.freeClass_eq_zero_of_acyclic_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeClass_eq_zero_of_acyclic_lie

/-! ### `FreeOrbitSpheres` -/

/--
info: 'TopComb.IsENR.finite_singH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.finite_singH

/--
info: 'TopComb.PointedGSpace.OrbitCopies' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.OrbitCopies

/--
info: 'TopComb.PointedGSpace.stabilizer_orbitCopies' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.stabilizer_orbitCopies

/--
info: 'TopComb.PointedGSpace.freeOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.freeOrbits

/--
info: 'TopComb.PointedGSpace.orbitPt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitPt

/--
info: 'TopComb.PointedGSpace.stabilizer_freeOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.stabilizer_freeOrbits

/--
info: 'TopComb.PointedGSpace.instContinuousSMulCarrierFreeOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.instContinuousSMulCarrierFreeOrbits

/--
info: 'TopComb.PointedGSpace.exists_complex_freeOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_complex_freeOrbits

/--
info: 'TopComb.PointedGSpace.isFiniteTypeGComplex_freeOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isFiniteTypeGComplex_freeOrbits

/--
info: 'TopComb.PointedGSpace.continuousSMul_iterSusp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.continuousSMul_iterSusp

/--
info: 'TopComb.PointedGSpace.instContinuousSMulCarrierIterSusp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.instContinuousSMulCarrierIterSusp

/--
info: 'TopComb.PointedGSpace.exists_iterSusp_desc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_iterSusp_desc

/--
info: 'TopComb.PointedGSpace.iterLoop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.iterLoop

/--
info: 'TopComb.PointedGSpace.iterClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.iterClass

/--
info: 'TopComb.PointedGSpace.exists_iterSusp_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_iterSusp_hom

/-! ### `HomotopyCoequalizer` -/

/--
info: 'TopComb.GDominated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GDominated

/--
info: 'TopComb.GHomotopyEquivalent.gDominated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomotopyEquivalent.gDominated

/--
info: 'TopComb.GDominated.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GDominated.trans

/--
info: 'TopComb.toI' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toI

/--
info: 'TopComb.continuous_toI' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_toI

/--
info: 'TopComb.toI_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toI_coe

/--
info: 'TopComb.toI_of_le_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toI_of_le_zero

/--
info: 'TopComb.toI_of_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toI_of_one_le

/--
info: 'TopComb.threePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.threePart

/--
info: 'TopComb.continuous_threePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_threePart

/--
info: 'TopComb.threePart_of_le_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.threePart_of_le_zero

/--
info: 'TopComb.threePart_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.threePart_of_mem

/--
info: 'TopComb.threePart_of_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.threePart_of_one_le

/--
info: 'TopComb.threePart_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.threePart_smul

/--
info: 'TopComb.cylEnds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylEnds

/--
info: 'TopComb.isClosed_cylEnds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_cylEnds

/--
info: 'TopComb.HoCoeq.glue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.glue

/--
info: 'TopComb.HoCoeq.glue_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.glue_zero

/--
info: 'TopComb.HoCoeq.glue_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.glue_one

/--
info: 'TopComb.HoCoeq.continuous_glue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.continuous_glue

/--
info: 'TopComb.HoCoeq.isEquivariantGluing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.isEquivariantGluing

/--
info: 'TopComb.HoCoeq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq

/--
info: 'TopComb.HoCoeq.instContinuousSMulOfLocallyCompactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.instContinuousSMulOfLocallyCompactSpace

/--
info: 'TopComb.HoCoeq.base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.base

/--
info: 'TopComb.HoCoeq.cyl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.cyl

/--
info: 'TopComb.HoCoeq.continuous_cyl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.continuous_cyl

/--
info: 'TopComb.HoCoeq.cyl_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.cyl_smul

/--
info: 'TopComb.HoCoeq.cyl_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.cyl_zero

/--
info: 'TopComb.HoCoeq.cyl_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.cyl_one

/--
info: 'TopComb.HoCoeq.cyl_or_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.cyl_or_base

/--
info: 'TopComb.HoCoeq.exists_desc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.exists_desc

/--
info: 'TopComb.HoCoeq.exists_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.exists_map

/--
info: 'TopComb.HoCoeq.isGHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.isGHomotopic

/--
info: 'TopComb.HoCoeq.dominated_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.dominated_base

/--
info: 'TopComb.HoCoeq.isGHomotopic_cut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.isGHomotopic_cut

/--
info: 'TopComb.HoCoeq.dominated_source_aux' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.dominated_source_aux

/--
info: 'TopComb.HoCoeq.dominated_source' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.dominated_source

/--
info: 'TopComb.HoCoeq.gHomotopyEquivalent_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.gHomotopyEquivalent_of_homotopic

/-! ### `InflatedOrbits` -/

/--
info: 'TopComb.PointedGSpace.inflate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.inflate

/--
info: 'TopComb.PointedGSpace.inflOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.inflOrbit

/--
info: 'TopComb.PointedGSpace.toInflOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.toInflOrbit

/--
info: 'TopComb.PointedGSpace.inflOrbitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.inflOrbitMap

/--
info: 'TopComb.PointedGSpace.toInflOrbit_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.toInflOrbit_comp

/--
info: 'TopComb.PointedGSpace.inflDesc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.inflDesc

/--
info: 'TopComb.PointedGSpace.toInflOrbit_inflDesc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.toInflOrbit_inflDesc

/--
info: 'TopComb.PointedGSpace.inflOrbit_smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.inflOrbit_smul_eq

/--
info: 'TopComb.PointedGSpace.continuousSMul_inflate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.continuousSMul_inflate

/--
info: 'TopComb.PointedGSpace.isGCofibration_ends_inflOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isGCofibration_ends_inflOrbit

/--
info: 'TopComb.PointedGSpace.inflEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.inflEquiv

/--
info: 'TopComb.PointedGSpace.inflEquiv_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.inflEquiv_map

/--
info: 'TopComb.PointedGSpace.orbitHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitHom

/--
info: 'TopComb.PointedGSpace.orbitHom_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitHom_map

/--
info: 'TopComb.PointedGSpace.injective_orbitHom_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.injective_orbitHom_iff

/--
info: 'TopComb.PointedGSpace.surjective_orbitHom_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.surjective_orbitHom_iff

/--
info: 'TopComb.PointedGSpace.orbitHom_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitHom_smul

/--
info: 'TopComb.PointedGSpace.inflSuspHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.inflSuspHom

/--
info: 'TopComb.PointedGSpace.injective_orbitHom_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.injective_orbitHom_susp

/--
info: 'TopComb.PointedGSpace.exists_inflSuspHom_section' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_inflSuspHom_section

/--
info: 'TopComb.PointedGSpace.surjective_orbitHom_of_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.surjective_orbitHom_of_susp

/--
info: 'TopComb.PointedGSpace.injective_orbitHom_iterSusp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.injective_orbitHom_iterSusp

/--
info: 'TopComb.PointedGSpace.inflConeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.inflConeHom

/--
info: 'TopComb.PointedGSpace.exists_inflConeHom_section' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_inflConeHom_section

/--
info: 'TopComb.PointedGSpace.subsingleton_reducedHomology_of_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.subsingleton_reducedHomology_of_orbit

/-! ### `IteratedSuspension` -/

/--
info: 'TopComb.PointedGSpace.isQuotientMap_suspPt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isQuotientMap_suspPt

/--
info: 'TopComb.PointedGSpace.suspPt_eq_pt_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.suspPt_eq_pt_iff

/--
info: 'TopComb.PointedGSpace.suspPt_inj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.suspPt_inj

/--
info: 'TopComb.PointedGSpace.smul_suspPt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.smul_suspPt

/--
info: 'TopComb.PointedGSpace.iterSusp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.iterSusp

/--
info: 'TopComb.PointedGSpace.cubePt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.cubePt

/--
info: 'TopComb.PointedGSpace.smul_cubePt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.smul_cubePt

/--
info: 'TopComb.PointedGSpace.isQuotientMap_cubePt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isQuotientMap_cubePt

/--
info: 'TopComb.PointedGSpace.continuous_cubePt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.continuous_cubePt

/--
info: 'TopComb.PointedGSpace.cubePt_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.cubePt_surjective

/--
info: 'TopComb.PointedGSpace.cubePt_eq_pt_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.cubePt_eq_pt_iff

/--
info: 'TopComb.PointedGSpace.cubePt_inj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.cubePt_inj

/--
info: 'TopComb.PointedGSpace.cubePt_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.cubePt_congr

/--
info: 'TopComb.PointedGSpace.exists_iterDesc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_iterDesc

/--
info: 'TopComb.PointedGSpace.iterDesc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.iterDesc

/--
info: 'TopComb.PointedGSpace.iterDesc_cubePt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.iterDesc_cubePt

/--
info: 'TopComb.PointedGSpace.iterSusp_hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.iterSusp_hom_ext

/-! ### `OrbitClasses` -/

/--
info: 'TopComb.freeSphereClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeSphereClass

/--
info: 'TopComb.PointedGSpace.HomotopyEquivalent.freeClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HomotopyEquivalent.freeClass_eq

/--
info: 'TopComb.freeSphereClass_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeSphereClass_succ

/--
info: 'TopComb.freeSphereClass_add_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeSphereClass_add_two

/--
info: 'TopComb.MappingConeInvariant.orbitSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingConeInvariant.orbitSpace

/--
info: 'TopComb.ConeGroup.toOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.toOrbit

/--
info: 'TopComb.ConeGroup.toOrbit_freeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.toOrbit_freeClass

/--
info: 'TopComb.ConeGroup.orbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.orbitClass

/--
info: 'TopComb.ConeGroup.orbitClass_freeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.orbitClass_freeClass

/--
info: 'TopComb.freeClass_eq_freeSphereClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeClass_eq_freeSphereClass

/--
info: 'TopComb.exists_freeClass_extension_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_freeClass_extension_lie

/--
info: 'TopComb.freeSphereClass_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeSphereClass_add

/--
info: 'TopComb.freeSphereSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeSphereSubgroup

/--
info: 'TopComb.freeSphereClass_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeSphereClass_mem

/--
info: 'TopComb.freeClass_mem_of_stablyFree_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeClass_mem_of_stablyFree_lie

/--
info: 'TopComb.exists_freeClass_concentrated_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_freeClass_concentrated_lie

/--
info: 'TopComb.ConeGroup.orbitClass_freeSphereClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.orbitClass_freeSphereClass

/--
info: 'TopComb.ConeGroup.injective_orbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.injective_orbitClass

/--
info: 'TopComb.exists_isFreeFiniteTypeGComplex_of_projective_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isFreeFiniteTypeGComplex_of_projective_lie

/--
info: 'TopComb.ConeGroup.surjective_orbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.surjective_orbitClass

/--
info: 'TopComb.ConeGroup.bijective_orbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.bijective_orbitClass

/--
info: 'TopComb.ConeGroup.orbitClassEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.orbitClassEquiv

/--
info: 'TopComb.ConeGroup.orbitClassEquiv_freeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.orbitClassEquiv_freeClass

/-! ### `OrbitComparison` -/

/--
info: 'TopComb.PointedGSpace.IsFreeComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.continuousSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.continuousSMul

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.exists_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.exists_complex

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.stabilizer

/--
info: 'TopComb.IsFreeFiniteTypeGComplex.isFreeComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFreeFiniteTypeGComplex.isFreeComplex

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.isGComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.isGComplex

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.susp

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.simplyConnectedSpace_susp_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.simplyConnectedSpace_susp_susp

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.subsingleton_susp_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.subsingleton_susp_susp

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.nonempty_susp_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.nonempty_susp_susp

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.exists_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.exists_cone

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.iterSusp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.iterSusp

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.subsingleton_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.subsingleton_orbit

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.nonempty_orbit_susp_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.nonempty_orbit_susp_susp

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.subsingleton_orbit_susp_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.subsingleton_orbit_susp_susp

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.subsingleton_orbit_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.subsingleton_orbit_cone

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.finite_orbit_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.finite_orbit_cone

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.finite_of_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.finite_of_cone

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.surjective_orbitHom_aux' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.surjective_orbitHom_aux

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.surjective_orbitHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.surjective_orbitHom

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.surjective_orbitHom_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.surjective_orbitHom_congr

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.subsingleton_of_orbit_aux' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.subsingleton_of_orbit_aux

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.subsingleton_of_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.subsingleton_of_orbit

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.subsingleton_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.subsingleton_iff

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.exists_attach' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.exists_attach

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.finite_of_orbit_aux' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.finite_of_orbit_aux

/--
info: 'TopComb.PointedGSpace.IsFreeComplex.isFreeFiniteTypeGComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFreeComplex.isFreeFiniteTypeGComplex

/-! ### `OrbitConnectivity` -/

/--
info: 'TopComb.GHomologyTheory.subsingleton_of_deformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.subsingleton_of_deformation

/--
info: 'TopComb.PointedGSpace.skeletonSubMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.skeletonSubMulAction

/--
info: 'TopComb.PointedGSpace.subsingleton_theory_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.subsingleton_theory_skeleton

/--
info: 'TopComb.PointedGSpace.exists_skeleton_contraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_skeleton_contraction

/--
info: 'TopComb.PointedGSpace.subsingleton_reducedHomology_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.subsingleton_reducedHomology_orbit

/-! ### `OrbitFiniteness` -/

/--
info: 'TopComb.IsGENR.exists_finite_domination' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.exists_finite_domination

/--
info: 'TopComb.GHomologyTheory.IsFinitelyGenerated.within_trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.IsFinitelyGenerated.within_trans

/--
info: 'TopComb.GHomologyTheory.isFinitelyGenerated_of_finite_cells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.isFinitelyGenerated_of_finite_cells

/--
info: 'TopComb.GHomologyTheory.IsFinitelyGenerated.of_domination' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.IsFinitelyGenerated.of_domination

/--
info: 'TopComb.IsGENR.isFinitelyGenerated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.isFinitelyGenerated

/--
info: 'TopComb.IsGENR.finite_singH_balancedOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.finite_singH_balancedOrbits

/-! ### `OrbitHomology` -/

/--
info: 'TopComb.PointedGSpace.injective_orbitHom_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.injective_orbitHom_zero

/--
info: 'TopComb.PointedGSpace.smul_orbitPt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.smul_orbitPt

/--
info: 'TopComb.PointedGSpace.orbitPt_or_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitPt_or_pt

/--
info: 'TopComb.PointedGSpace.discreteTopology_orbit_freeOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.discreteTopology_orbit_freeOrbits

/--
info: 'TopComb.PointedGSpace.injective_orbitHom_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.injective_orbitHom_sphere

/--
info: 'TopComb.PointedGSpace.orbitLoop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitLoop

/--
info: 'TopComb.PointedGSpace.orbitLoop_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitLoop_apply

/--
info: 'TopComb.PointedGSpace.smul_wedgeLoop_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.smul_wedgeLoop_apply

/--
info: 'TopComb.PointedGSpace.exists_orbitSphereIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_orbitSphereIso

/--
info: 'TopComb.PointedGSpace.absoluteEquiv_orbitHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.absoluteEquiv_orbitHom

/--
info: 'TopComb.PointedGSpace.exists_orbitSphereBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_orbitSphereBasis

/--
info: 'TopComb.PointedGSpace.subsingleton_reducedHomology_orbitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.subsingleton_reducedHomology_orbitSphere

/--
info: 'TopComb.PointedGSpace.exists_orbitHom_eq_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_orbitHom_eq_smul

/--
info: 'TopComb.PointedGSpace.surjective_orbitHom_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.surjective_orbitHom_sphere

/-! ### `OrbitSpaceFiniteness` -/

/--
info: 'TopComb.instSubsingletonCarrierQuotientSubgroupOrbitPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.instSubsingletonCarrierQuotientSubgroupOrbitPoint

/--
info: 'TopComb.PointedGSpace.homotopyEquivalent_orbit_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.homotopyEquivalent_orbit_susp

/--
info: 'TopComb.PointedGSpace.isGComplex_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isGComplex_orbit

/--
info: 'TopComb.PointedGSpace.nonempty_reducedHomology_orbit_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.nonempty_reducedHomology_orbit_susp

/--
info: 'TopComb.PointedGSpace.subsingleton_reducedHomology_orbit_susp_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.subsingleton_reducedHomology_orbit_susp_zero

/--
info: 'TopComb.IsFreeFiniteTypeGComplex.subsingleton_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFreeFiniteTypeGComplex.subsingleton_orbit

/--
info: 'TopComb.isFreeFiniteTypeGComplex_iterSusp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFreeFiniteTypeGComplex_iterSusp

/--
info: 'TopComb.exists_complex_iterSusp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_complex_iterSusp

/--
info: 'TopComb.subsingleton_reducedHomology_iterSusp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_reducedHomology_iterSusp

/--
info: 'TopComb.IsFreeFiniteTypeGComplex.finite_int_reducedHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFreeFiniteTypeGComplex.finite_int_reducedHomology

/--
info: 'TopComb.exists_freeClass_attach_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_freeClass_attach_lie

/--
info: 'TopComb.isFreeFiniteTypeGComplex_orbit_freeOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFreeFiniteTypeGComplex_orbit_freeOrbits

/--
info: 'TopComb.finite_reducedHomology_orbit_iterSusp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_reducedHomology_orbit_iterSusp

/--
info: 'TopComb.PointedGSpace.exists_exact_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_exact_orbit

/--
info: 'TopComb.IsFreeFiniteTypeGComplex.finite_reducedHomology_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFreeFiniteTypeGComplex.finite_reducedHomology_orbit

/--
info: 'TopComb.IsFreeFiniteTypeGComplex.orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFreeFiniteTypeGComplex.orbit

/-! ### `OrbitSpaceFunctor` -/

/--
info: 'TopComb.PointedGSpace.orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbit

/--
info: 'TopComb.PointedGSpace.orbitMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitMk

/--
info: 'TopComb.PointedGSpace.orbitMk_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitMk_pt

/--
info: 'TopComb.PointedGSpace.smul_orbitMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.smul_orbitMk

/--
info: 'TopComb.PointedGSpace.orbitMk_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitMk_eq_iff

/--
info: 'TopComb.PointedGSpace.orbitMk_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitMk_surjective

/--
info: 'TopComb.PointedGSpace.orbitMk_eq_pt_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitMk_eq_pt_iff

/--
info: 'TopComb.PointedGSpace.isQuotientMap_orbitMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isQuotientMap_orbitMk

/--
info: 'TopComb.PointedGSpace.continuous_orbitMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.continuous_orbitMk

/--
info: 'TopComb.PointedGSpace.orbit_hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbit_hom_ext

/--
info: 'TopComb.PointedGSpace.orbitDesc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitDesc

/--
info: 'TopComb.PointedGSpace.orbitDesc_orbitMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitDesc_orbitMk

/--
info: 'TopComb.PointedGSpace.orbitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitMap

/--
info: 'TopComb.PointedGSpace.orbitMap_orbitMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitMap_orbitMk

/--
info: 'TopComb.PointedGSpace.orbitFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitFunctor

/--
info: 'TopComb.PointedGSpace.continuousSMul_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.continuousSMul_orbit

/--
info: 'TopComb.PointedGSpace.isOpenQuotientMap_orbitMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isOpenQuotientMap_orbitMk

/--
info: 'TopComb.PointedGSpace.Homotopic.orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.Homotopic.orbit

/--
info: 'TopComb.PointedGSpace.IsHomotopyEquivalence.orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsHomotopyEquivalence.orbit

/--
info: 'TopComb.PointedGSpace.HomotopyEquivalent.orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HomotopyEquivalent.orbit

/--
info: 'TopComb.PointedGSpace.orbitMk_conePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitMk_conePoint

/--
info: 'TopComb.PointedGSpace.orbitConeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitConeHom

/--
info: 'TopComb.PointedGSpace.coneOrbitHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.coneOrbitHom

/--
info: 'TopComb.PointedGSpace.orbitConeIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitConeIso

/--
info: 'TopComb.PointedGSpace.isCofibrationSequence_orbitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isCofibrationSequence_orbitMap

/--
info: 'TopComb.PointedGSpace.IsCofibrationSequence.orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsCofibrationSequence.orbit

/--
info: 'TopComb.PointedGSpace.exists_orbitComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_orbitComplex

/--
info: 'TopComb.PointedGSpace.stabilizer_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.stabilizer_orbit

/-! ### `OrbitTypeClass` -/

/--
info: 'TopComb.PointedGSpace.isClosedMap_cutMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isClosedMap_cutMk

/--
info: 'TopComb.PointedGSpace.partComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.partComplex

/--
info: 'TopComb.PointedGSpace.isFinitelyGeneratedOn_part_of_cut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isFinitelyGeneratedOn_part_of_cut

/--
info: 'TopComb.PointedGSpace.IsFiniteTypeGComplex.part_of_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFiniteTypeGComplex.part_of_homology

/--
info: 'TopComb.PointedGSpace.IsFiniteTypeGComplex.cut_of_part' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFiniteTypeGComplex.cut_of_part

/--
info: 'TopComb.PointedGSpace.IsFiniteTypeGComplex.part_Ici' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFiniteTypeGComplex.part_Ici

/--
info: 'TopComb.PointedGSpace.IsFiniteTypeGComplex.part' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFiniteTypeGComplex.part

/--
info: 'TopComb.isOrbitTypeClass_isFiniteTypeGComplex_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrbitTypeClass_isFiniteTypeGComplex_lie

/-! ### `ProductDomination` -/

/--
info: 'TopComb.RelGCWComplex.skeletonSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.skeletonSub

/--
info: 'TopComb.RelGCWComplex.exists_diskAttachment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_diskAttachment

/--
info: 'TopComb.continuous_of_sum_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_of_sum_prod

/--
info: 'TopComb.instDeltaGeneratedSpaceFixedDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.instDeltaGeneratedSpaceFixedDisk

/--
info: 'TopComb.instLocallyCompactSpaceFixedDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.instLocallyCompactSpaceFixedDisk

/--
info: 'TopComb.DiskAttachment.deltaProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiskAttachment.deltaProd

/--
info: 'TopComb.isBoundedlyDominated_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isBoundedlyDominated_of_isEmpty

/--
info: 'TopComb.IsBoundedGComplex.isBoundedlyDominated_deltaProd_of_retractSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBoundedGComplex.isBoundedlyDominated_deltaProd_of_retractSum

/--
info: 'TopComb.gHomotopyEquivalent_deltaProd_swap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gHomotopyEquivalent_deltaProd_swap

/--
info: 'TopComb.IsBoundedGComplex.isBoundedlyDominated_deltaProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBoundedGComplex.isBoundedlyDominated_deltaProd

/--
info: 'TopComb.IsBoundedGComplex.exists_gHomotopyEquivalent_deltaProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBoundedGComplex.exists_gHomotopyEquivalent_deltaProd

/-! ### `RelativeOrbits` -/

/--
info: 'TopComb.finite_singH_of_relativeHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_singH_of_relativeHomeomorph

/--
info: 'TopComb.cosetFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetFixed

/--
info: 'TopComb.mem_cosetFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_cosetFixed

/--
info: 'TopComb.stabilizer_cosetFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_cosetFixed

/--
info: 'TopComb.isClosed_cosetFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_cosetFixed

/--
info: 'TopComb.isGENR_cosetFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGENR_cosetFixed

/--
info: 'TopComb.BalancedOrbits.swapHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BalancedOrbits.swapHomeomorph

/--
info: 'TopComb.BalancedOrbits.exists_deformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BalancedOrbits.exists_deformation

/--
info: 'TopComb.PointedGSpace.isClosedMap_evalPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isClosedMap_evalPair

/--
info: 'TopComb.PointedGSpace.finite_singH_fixedPoints_of_orbitType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.finite_singH_fixedPoints_of_orbitType

/-! ### `RetractSums` -/

/--
info: 'TopComb.IsRetractSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRetractSum

/--
info: 'TopComb.IsGENR.isRetractSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.isRetractSum

/--
info: 'TopComb.isRetractSum_sigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isRetractSum_sigma

/--
info: 'TopComb.IsRetractSum.continuousSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRetractSum.continuousSMul

/--
info: 'TopComb.IsRetractSum.deltaGeneratedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRetractSum.deltaGeneratedSpace

/--
info: 'TopComb.IsRetractSum.locallyCompactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRetractSum.locallyCompactSpace

/--
info: 'TopComb.IsRetractSum.prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRetractSum.prod

/--
info: 'TopComb.IsRetractSum.isBoundedlyDominated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRetractSum.isBoundedlyDominated

/--
info: 'TopComb.GCellAttachment.exists_retractSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.exists_retractSum

/-! ### `SmashProducts` -/

/--
info: 'TopComb.DeltaProd.continuousSMul_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DeltaProd.continuousSMul_of_lie

/--
info: 'TopComb.PointedGSpace.continuousSMul_deltaSmash_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.continuousSMul_deltaSmash_of_lie

/--
info: 'TopComb.PointedGSpace.IsFiniteTypeGComplex.deltaGeneratedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFiniteTypeGComplex.deltaGeneratedSpace

/--
info: 'TopComb.GHomotopyEquivalent.homotopyEquivalent_addBasepoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomotopyEquivalent.homotopyEquivalent_addBasepoint

/--
info: 'TopComb.IsBoundedFiniteType.exists_gHomotopyEquivalent_deltaProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBoundedFiniteType.exists_gHomotopyEquivalent_deltaProd

/--
info: 'TopComb.PointedGSpace.IsFiniteTypeGSpace.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFiniteTypeGSpace.congr

/--
info: 'TopComb.PointedGSpace.isFiniteTypeGSpace_deltaSmash_plus_plus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isFiniteTypeGSpace_deltaSmash_plus_plus

/--
info: 'TopComb.PointedGSpace.isBoundedFiniteType_basePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isBoundedFiniteType_basePoint

/--
info: 'TopComb.PointedGSpace.IsFiniteTypeGComplex.deltaSmash_of_plus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFiniteTypeGComplex.deltaSmash_of_plus

/--
info: 'TopComb.PointedGSpace.IsFiniteTypeGComplex.isFiniteTypeGSpace_deltaSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFiniteTypeGComplex.isFiniteTypeGSpace_deltaSmash

/--
info: 'TopComb.PointedGSpace.isFiniteTypeGComplex_sphereZero_of_topologicalGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isFiniteTypeGComplex_sphereZero_of_topologicalGroup

/--
info: 'TopComb.PointedGSpace.IsDeltaFiniteTypeGSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsDeltaFiniteTypeGSpace

/--
info: 'TopComb.PointedGSpace.IsFiniteTypeGComplex.isDeltaFiniteTypeGSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsFiniteTypeGComplex.isDeltaFiniteTypeGSpace

/--
info: 'TopComb.PointedGSpace.isDeltaSmashClass_isDeltaFiniteTypeGSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isDeltaSmashClass_isDeltaFiniteTypeGSpace

/--
info: 'TopComb.ConeGroup.deltaFiniteTypeEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.deltaFiniteTypeEquiv

/--
info: 'TopComb.ConeGroup.deltaFiniteTypeEquiv_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.deltaFiniteTypeEquiv_univ

/--
info: 'TopComb.ConeGroup.commRingOfAddEquiv' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.commRingOfAddEquiv

/--
info: 'TopComb.ConeGroup.finiteTypeCommRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.finiteTypeCommRing

/--
info: 'TopComb.ConeGroup.finiteTypeCommRing_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.finiteTypeCommRing_one

/--
info: 'TopComb.ConeGroup.finiteTypeCommRing_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.finiteTypeCommRing_mul

/-! ### `Telescope` -/

/--
info: 'TopComb.continuous_natCopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_natCopy

/--
info: 'TopComb.HoCoeq.isGHomotopic_torus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.isGHomotopic_torus

/--
info: 'TopComb.HoCoeq.torus_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.torus_comp

/--
info: 'TopComb.HoCoeq.shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.shift

/--
info: 'TopComb.HoCoeq.shiftPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.shiftPoint

/--
info: 'TopComb.HoCoeq.shiftPoint_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.shiftPoint_eq

/--
info: 'TopComb.HoCoeq.continuous_shiftPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.continuous_shiftPoint

/--
info: 'TopComb.HoCoeq.shiftPoint_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.shiftPoint_smul

/--
info: 'TopComb.HoCoeq.contractTime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.contractTime

/--
info: 'TopComb.HoCoeq.continuous_contractTime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.continuous_contractTime

/--
info: 'TopComb.HoCoeq.contractTime_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.contractTime_one

/--
info: 'TopComb.HoCoeq.contractTime_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.contractTime_zero

/--
info: 'TopComb.HoCoeq.contractTime_zero_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.contractTime_zero_zero

/--
info: 'TopComb.HoCoeq.contractTime_one_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.contractTime_one_left

/--
info: 'TopComb.HoCoeq.shiftPoint_contractTime_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.shiftPoint_contractTime_zero

/--
info: 'TopComb.HoCoeq.gHomotopyEquivalent_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HoCoeq.gHomotopyEquivalent_shift

/--
info: 'TopComb.IsBoundedlyDominated.exists_gHomotopyEquivalent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBoundedlyDominated.exists_gHomotopyEquivalent
