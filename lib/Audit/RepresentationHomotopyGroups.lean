module

import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.IsotropyStrata
import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.Products
import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.RepresentationExcision
import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.SquareSequence

/-! The declarations in `TopComb/EquivariantHomotopy/RepresentationHomotopyGroups`: homotopy groups
indexed by representations, their exact sequence and excision, the exact homotopy sequence of a map,
and equivariant homotopy equivalences of spaces with numerable isotropy strata. Each
`#print axioms` is guarded to list only Lean's three standard axioms. -/

#check TopComb.AddSphere
/--
info: 'TopComb.AddSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddSphere

#check TopComb.cubeSphere
/--
info: 'TopComb.cubeSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cubeSphere

#check TopComb.coneSphere
/--
info: 'TopComb.coneSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneSphere

#check TopComb.isCollapse_cubeSphere
/--
info: 'TopComb.isCollapse_cubeSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCollapse_cubeSphere

#check TopComb.isCollapse_coneSphere
/--
info: 'TopComb.isCollapse_coneSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCollapse_coneSphere

#check TopComb.cubeClassesEquiv
/--
info: 'TopComb.cubeClassesEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cubeClassesEquiv

#check TopComb.ConeClasses
/--
info: 'TopComb.ConeClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeClasses

#check TopComb.relCubeClassesEquiv
/--
info: 'TopComb.relCubeClassesEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relCubeClassesEquiv

#check TopComb.RepHomotopyGroup
/--
info: 'TopComb.RepHomotopyGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepHomotopyGroup

#check TopComb.RepHomotopyGroup.map
/--
info: 'TopComb.RepHomotopyGroup.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepHomotopyGroup.map

#check TopComb.RepHomotopyGroup.map_eq_of_homotopic
/--
info: 'TopComb.RepHomotopyGroup.map_eq_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepHomotopyGroup.map_eq_of_homotopic

#check TopComb.RepHomotopyGroup.cubeEquiv
/--
info: 'TopComb.RepHomotopyGroup.cubeEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepHomotopyGroup.cubeEquiv

#check TopComb.RepHomotopyGroup.group
/--
info: 'TopComb.RepHomotopyGroup.group' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepHomotopyGroup.group

#check TopComb.RepHomotopyGroup.commGroup
/--
info: 'TopComb.RepHomotopyGroup.commGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepHomotopyGroup.commGroup

#check TopComb.RepHomotopyGroup.mapHom
/--
info: 'TopComb.RepHomotopyGroup.mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepHomotopyGroup.mapHom

#check TopComb.RepHomotopyGroup.mk_mul_mk
/--
info: 'TopComb.RepHomotopyGroup.mk_mul_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepHomotopyGroup.mk_mul_mk

#check TopComb.RelRepHomotopyGroup
/--
info: 'TopComb.RelRepHomotopyGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRepHomotopyGroup

#check TopComb.RelRepHomotopyGroup.map
/--
info: 'TopComb.RelRepHomotopyGroup.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRepHomotopyGroup.map

#check TopComb.RelRepHomotopyGroup.boundary
/--
info: 'TopComb.RelRepHomotopyGroup.boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRepHomotopyGroup.boundary

#check TopComb.RelRepHomotopyGroup.boundary_map
/--
info: 'TopComb.RelRepHomotopyGroup.boundary_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRepHomotopyGroup.boundary_map

#check TopComb.RelRepHomotopyGroup.ofAbsolute
/--
info: 'TopComb.RelRepHomotopyGroup.ofAbsolute' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRepHomotopyGroup.ofAbsolute

#check TopComb.RelRepHomotopyGroup.ofAbsolute_map
/--
info: 'TopComb.RelRepHomotopyGroup.ofAbsolute_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRepHomotopyGroup.ofAbsolute_map

#check TopComb.RelRepHomotopyGroup.group
/--
info: 'TopComb.RelRepHomotopyGroup.group' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRepHomotopyGroup.group

#check TopComb.RelRepHomotopyGroup.commGroup
/--
info: 'TopComb.RelRepHomotopyGroup.commGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRepHomotopyGroup.commGroup

#check TopComb.RelRepHomotopyGroup.mapHom
/--
info: 'TopComb.RelRepHomotopyGroup.mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRepHomotopyGroup.mapHom

#check TopComb.RelRepHomotopyGroup.boundaryHom
/--
info: 'TopComb.RelRepHomotopyGroup.boundaryHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRepHomotopyGroup.boundaryHom

#check TopComb.RelRepHomotopyGroup.ofAbsoluteHom
/--
info: 'TopComb.RelRepHomotopyGroup.ofAbsoluteHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRepHomotopyGroup.ofAbsoluteHom

#check TopComb.RelRepHomotopyGroup.mk_mul_mk
/--
info: 'TopComb.RelRepHomotopyGroup.mk_mul_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRepHomotopyGroup.mk_mul_mk

#check TopComb.mem_range_inclusion_iff
/--
info: 'TopComb.mem_range_inclusion_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_inclusion_iff

#check TopComb.mem_range_toRelative_iff
/--
info: 'TopComb.mem_range_toRelative_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_toRelative_iff

#check TopComb.mem_range_boundary_iff
/--
info: 'TopComb.mem_range_boundary_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_boundary_iff

#check TopComb.HasDiskLifting.of_homotopyRetract
/--
info: 'TopComb.HasDiskLifting.of_homotopyRetract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasDiskLifting.of_homotopyRetract

#check TopComb.isNConnected_of_homotopyRetract
/--
info: 'TopComb.isNConnected_of_homotopyRetract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNConnected_of_homotopyRetract

#check TopComb.hasDiskLifting_pathInclusion_of_constPath
/--
info: 'TopComb.hasDiskLifting_pathInclusion_of_constPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasDiskLifting_pathInclusion_of_constPath

#check TopComb.hasDiskLifting_pathInclusion_of_isOpen
/--
info: 'TopComb.hasDiskLifting_pathInclusion_of_isOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasDiskLifting_pathInclusion_of_isOpen

#check TopComb.hasCollarDeformation_of_hasHomotopyExtensionProperty
/--
info: 'TopComb.hasCollarDeformation_of_hasHomotopyExtensionProperty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCollarDeformation_of_hasHomotopyExtensionProperty

#check TopComb.hasDiskLifting_pathInclusion_of_isClosed
/--
info: 'TopComb.hasDiskLifting_pathInclusion_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasDiskLifting_pathInclusion_of_isClosed

#check TopComb.coneClassesEquivPaths
/--
info: 'TopComb.coneClassesEquivPaths' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneClassesEquivPaths

#check TopComb.FixedPairVanishes
/--
info: 'TopComb.FixedPairVanishes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPairVanishes

#check TopComb.isNuEquivalence_pathExcision
/--
info: 'TopComb.isNuEquivalence_pathExcision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNuEquivalence_pathExcision

#check TopComb.surjective_coneExcision
/--
info: 'TopComb.surjective_coneExcision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_coneExcision

#check TopComb.bijective_coneExcision
/--
info: 'TopComb.bijective_coneExcision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_coneExcision

#check TopComb.surjective_coneClasses_excision
/--
info: 'TopComb.surjective_coneClasses_excision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_coneClasses_excision

#check TopComb.bijective_coneClasses_excision
/--
info: 'TopComb.bijective_coneClasses_excision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_coneClasses_excision

#check TopComb.RelGCWComplex.IsSubcomplex.relInter
/--
info: 'TopComb.RelGCWComplex.IsSubcomplex.relInter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.IsSubcomplex.relInter

#check TopComb.finrank_repFixed_trivialRep_prod
/--
info: 'TopComb.finrank_repFixed_trivialRep_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_repFixed_trivialRep_prod

#check TopComb.RelRepHomotopyGroup.excision
/--
info: 'TopComb.RelRepHomotopyGroup.excision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRepHomotopyGroup.excision

#check TopComb.RelRepHomotopyGroup.excision_mul
/--
info: 'TopComb.RelRepHomotopyGroup.excision_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRepHomotopyGroup.excision_mul

#check TopComb.RelRepHomotopyGroup.surjective_excision
/--
info: 'TopComb.RelRepHomotopyGroup.surjective_excision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRepHomotopyGroup.surjective_excision

#check TopComb.RelRepHomotopyGroup.bijective_excision
/--
info: 'TopComb.RelRepHomotopyGroup.bijective_excision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRepHomotopyGroup.bijective_excision

#check TopComb.MapHomotopyGroup
/--
info: 'TopComb.MapHomotopyGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapHomotopyGroup

#check TopComb.MapHomotopyGroup.mem_range_map_iff
/--
info: 'TopComb.MapHomotopyGroup.mem_range_map_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapHomotopyGroup.mem_range_map_iff

#check TopComb.MapHomotopyGroup.mem_range_ofTarget_iff
/--
info: 'TopComb.MapHomotopyGroup.mem_range_ofTarget_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapHomotopyGroup.mem_range_ofTarget_iff

#check TopComb.MapHomotopyGroup.mem_range_toSource_iff
/--
info: 'TopComb.MapHomotopyGroup.mem_range_toSource_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapHomotopyGroup.mem_range_toSource_iff

#check TopComb.MapHomotopyGroup.ofTargetHom
/--
info: 'TopComb.MapHomotopyGroup.ofTargetHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapHomotopyGroup.ofTargetHom

#check TopComb.MapHomotopyGroup.toSourceHom
/--
info: 'TopComb.MapHomotopyGroup.toSourceHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapHomotopyGroup.toSourceHom

#check TopComb.exists_cubeDisk_deformation
/--
info: 'TopComb.exists_cubeDisk_deformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cubeDisk_deformation

#check TopComb.exists_cylinderMap_of_square
/--
info: 'TopComb.exists_cylinderMap_of_square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cylinderMap_of_square

#check TopComb.exists_cylinderHomotopy
/--
info: 'TopComb.exists_cylinderHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cylinderHomotopy

#check TopComb.bijective_mapToSquare
/--
info: 'TopComb.bijective_mapToSquare' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_mapToSquare

#check TopComb.mapSquareEquiv
/--
info: 'TopComb.mapSquareEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapSquareEquiv

#check TopComb.SquareHomotopySet.group
/--
info: 'TopComb.SquareHomotopySet.group' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareHomotopySet.group

#check TopComb.SquareHomotopySet.commGroup
/--
info: 'TopComb.SquareHomotopySet.commGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareHomotopySet.commGroup

#check TopComb.SquareHomotopySet.one_eq_default
/--
info: 'TopComb.SquareHomotopySet.one_eq_default' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareHomotopySet.one_eq_default

#check TopComb.squareOfTarget
/--
info: 'TopComb.squareOfTarget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.squareOfTarget

#check TopComb.squareOfTarget_mk
/--
info: 'TopComb.squareOfTarget_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.squareOfTarget_mk

#check TopComb.squareToSource
/--
info: 'TopComb.squareToSource' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.squareToSource

#check TopComb.squareToSource_mk
/--
info: 'TopComb.squareToSource_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.squareToSource_mk

#check TopComb.exists_square_openBox
/--
info: 'TopComb.exists_square_openBox' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_square_openBox

#check TopComb.mem_range_map_iff_squareOfTarget
/--
info: 'TopComb.mem_range_map_iff_squareOfTarget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_map_iff_squareOfTarget

#check TopComb.mem_range_squareOfTarget_iff
/--
info: 'TopComb.mem_range_squareOfTarget_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_squareOfTarget_iff

#check TopComb.mem_range_squareToSource_iff
/--
info: 'TopComb.mem_range_squareToSource_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_squareToSource_iff

#check TopComb.squareOfTargetHom
/--
info: 'TopComb.squareOfTargetHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.squareOfTargetHom

#check TopComb.squareToSourceHom
/--
info: 'TopComb.squareToSourceHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.squareToSourceHom

#check TopComb.continuousSMul_weyl
/--
info: 'TopComb.continuousSMul_weyl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_weyl

#check TopComb.isGCofibration_largerIsotropy
/--
info: 'TopComb.isGCofibration_largerIsotropy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGCofibration_largerIsotropy

#check TopComb.IsPartialLift.exists_extension
/--
info: 'TopComb.IsPartialLift.exists_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPartialLift.exists_extension

#check TopComb.HasNumerableStrata
/--
info: 'TopComb.HasNumerableStrata' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasNumerableStrata

#check TopComb.HasNumerableStrata.exists_partialLift
/--
info: 'TopComb.HasNumerableStrata.exists_partialLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasNumerableStrata.exists_partialLift

#check TopComb.HasNumerableStrata.exists_lift
/--
info: 'TopComb.HasNumerableStrata.exists_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasNumerableStrata.exists_lift

#check TopComb.HasNumerableStrata.exists_gHomotopyInverse
/--
info: 'TopComb.HasNumerableStrata.exists_gHomotopyInverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasNumerableStrata.exists_gHomotopyInverse
