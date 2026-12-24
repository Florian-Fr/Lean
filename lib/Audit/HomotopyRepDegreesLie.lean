module

import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.CellDimensions
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.CellModels
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.CellwiseLifting
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.DegreeChange
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.DegreeCongruences
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.DegreeInvariant
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.FiniteGroups
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.FixedSetLifting
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.GeometricModels
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.HomotopyTypes
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.InfiniteWeylGroups
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.Injectivity
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.IsotropyInduction
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.IsotropyLifting
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.LargeSpheres
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.LinearModels
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.ModelMaps
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.NormalizerLifting
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.PicardGroup
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.PrimeDegrees
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.ProductGroupJoin
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.SelfMaps
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.TorusDegrees
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.TorusHomotopies
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.WeylDegrees
import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.WeylMaps

/-! Degrees of maps between homotopy representations and the group `Pic(G)` for compact Lie
groups: the main statements of `TopComb/EquivariantHomotopy/HomotopyRepDegreesLie/`. Each
`#print axioms` is guarded to list only Lean's three standard axioms. -/

#check @TopComb.GCWComplex.hasCoveringDimLE_of_cells
/--
info: 'TopComb.GCWComplex.hasCoveringDimLE_of_cells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCWComplex.hasCoveringDimLE_of_cells

#check @TopComb.GCWComplex.hasCoveringDimLT_fixedPoints
/--
info: 'TopComb.GCWComplex.hasCoveringDimLT_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCWComplex.hasCoveringDimLT_fixedPoints

#check @TopComb.HomotopyRep.CellModel.spherical
/--
info: 'TopComb.HomotopyRep.CellModel.spherical' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.spherical

#check @TopComb.HomotopyRep.SphericalSpace
/--
info: 'TopComb.HomotopyRep.SphericalSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.SphericalSpace

#check @TopComb.HomotopyRep.HasCellModel.join
/--
info: 'TopComb.HomotopyRep.HasCellModel.join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.HasCellModel.join

#check @TopComb.HasExtensionLifting.trans
/--
info: 'TopComb.HasExtensionLifting.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasExtensionLifting.trans

#check @TopComb.GCellAttachment.hasExtensionLifting
/--
info: 'TopComb.GCellAttachment.hasExtensionLifting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.hasExtensionLifting

#check @TopComb.RelGCWComplex.hasExtensionLifting_of_cells
/--
info: 'TopComb.RelGCWComplex.hasExtensionLifting_of_cells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.hasExtensionLifting_of_cells

#check @TopComb.HomotopyRep.CellModel.exists_transfer
/--
info: 'TopComb.HomotopyRep.CellModel.exists_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.exists_transfer

#check @TopComb.HomotopyRep.CellModel.exists_degreeFunction_eq
/--
info: 'TopComb.HomotopyRep.CellModel.exists_degreeFunction_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.exists_degreeFunction_eq

#check @TopComb.HomotopyRep.CellModel.exists_isUnit_degreeFunction
/--
info: 'TopComb.HomotopyRep.CellModel.exists_isUnit_degreeFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.exists_isUnit_degreeFunction

#check @TopComb.largerClassCoeff
/--
info: 'TopComb.largerClassCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.largerClassCoeff

#check @TopComb.LieCongruences.modEq_finsum
/--
info: 'TopComb.LieCongruences.modEq_finsum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruences.modEq_finsum

#check @TopComb.HomotopyRep.CellModel.degreeFunction_modEq_finsum
/--
info: 'TopComb.HomotopyRep.CellModel.degreeFunction_modEq_finsum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.degreeFunction_modEq_finsum

#check @TopComb.HomotopyRep.HasLieDegrees
/--
info: 'TopComb.HomotopyRep.HasLieDegrees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.HasLieDegrees

#check @TopComb.HomotopyRep.HasLieDegrees.liePicardClass_eq
/--
info: 'TopComb.HomotopyRep.HasLieDegrees.liePicardClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.HasLieDegrees.liePicardClass_eq

#check @TopComb.HomotopyRep.IsLieDegreeClass.unique
/--
info: 'TopComb.HomotopyRep.IsLieDegreeClass.unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.IsLieDegreeClass.unique

#check @TopComb.HomotopyRep.lieDegreeInvariant
/--
info: 'TopComb.HomotopyRep.lieDegreeInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.lieDegreeInvariant

#check @TopComb.HomotopyRep.weylExponent_eq_weylLcm
/--
info: 'TopComb.HomotopyRep.weylExponent_eq_weylLcm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.weylExponent_eq_weylLcm

#check @TopComb.HomotopyRep.finiteClassFunctionEquiv
/--
info: 'TopComb.HomotopyRep.finiteClassFunctionEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.finiteClassFunctionEquiv

#check @TopComb.HomotopyRep.finitePicardEquiv
/--
info: 'TopComb.HomotopyRep.finitePicardEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.finitePicardEquiv

#check @TopComb.HomotopyRep.lieDegreeInvariant_of_finite
/--
info: 'TopComb.HomotopyRep.lieDegreeInvariant_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.lieDegreeInvariant_of_finite

#check @TopComb.HomotopyRep.degreeInvariant_injective_of_lie
/--
info: 'TopComb.HomotopyRep.degreeInvariant_injective_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.degreeInvariant_injective_of_lie

#check @TopComb.GCWComplex.hasExtensionLifting_types
/--
info: 'TopComb.GCWComplex.hasExtensionLifting_types' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCWComplex.hasExtensionLifting_types

#check @TopComb.hasCoveringDimLE_image_pointsOfType
/--
info: 'TopComb.hasCoveringDimLE_image_pointsOfType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_image_pointsOfType

#check @TopComb.exists_isLocallyEuclideanAt_orbit
/--
info: 'TopComb.exists_isLocallyEuclideanAt_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLocallyEuclideanAt_orbit

#check @TopComb.HomotopyRep.Geometric.orbitBound
/--
info: 'TopComb.HomotopyRep.Geometric.orbitBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.Geometric.orbitBound

#check @TopComb.HomotopyRep.Geometric.weyl
/--
info: 'TopComb.HomotopyRep.Geometric.weyl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.Geometric.weyl

#check @TopComb.HomotopyRep.Geometric.cellModel
/--
info: 'TopComb.HomotopyRep.Geometric.cellModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.Geometric.cellModel

#check @TopComb.HomotopyRep.cellModelTypes
/--
info: 'TopComb.HomotopyRep.cellModelTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.cellModelTypes

#check @TopComb.HomotopyRep.HasCellModel.exists_modelMaps
/--
info: 'TopComb.HomotopyRep.HasCellModel.exists_modelMaps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.HasCellModel.exists_modelMaps

#check @TopComb.HomotopyRep.HasCellModel.associated_degreeFunction_of_isTorusExtension
/--
info: 'TopComb.HomotopyRep.HasCellModel.associated_degreeFunction_of_isTorusExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.HasCellModel.associated_degreeFunction_of_isTorusExtension

#check @TopComb.HomotopyRep.HasCellModel.isCoprime_degreeFunction_iff
/--
info: 'TopComb.HomotopyRep.HasCellModel.isCoprime_degreeFunction_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.HasCellModel.isCoprime_degreeFunction_iff

#check @TopComb.HomotopyRep.HasCellModel.exists_isCoprime_degreeFunction
/--
info: 'TopComb.HomotopyRep.HasCellModel.exists_isCoprime_degreeFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.HasCellModel.exists_isCoprime_degreeFunction

#check @TopComb.HomotopyRep.HasCellModel.exists_inverse_modEq
/--
info: 'TopComb.HomotopyRep.HasCellModel.exists_inverse_modEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.HasCellModel.exists_inverse_modEq

#check @TopComb.HomotopyRep.HasCellModel.exists_ghost_eq_degreeFunction
/--
info: 'TopComb.HomotopyRep.HasCellModel.exists_ghost_eq_degreeFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.HasCellModel.exists_ghost_eq_degreeFunction

#check @TopComb.HomotopyRep.HasCellModel.liePicardClass_eq
/--
info: 'TopComb.HomotopyRep.HasCellModel.liePicardClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.HasCellModel.liePicardClass_eq

#check @TopComb.HomotopyRep.lieDegreeInvariant_eq_of_hasCellModel
/--
info: 'TopComb.HomotopyRep.lieDegreeInvariant_eq_of_hasCellModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.lieDegreeInvariant_eq_of_hasCellModel

#check @TopComb.hasCoveringDimLE_quotient_of_infinite
/--
info: 'TopComb.hasCoveringDimLE_quotient_of_infinite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_quotient_of_infinite

#check @TopComb.hasCoveringDimLE_image_of_infinite
/--
info: 'TopComb.hasCoveringDimLE_image_of_infinite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_image_of_infinite

#check @TopComb.HomotopyRep.CellModel.hasExtensionLifting
/--
info: 'TopComb.HomotopyRep.CellModel.hasExtensionLifting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.hasExtensionLifting

#check @TopComb.HomotopyRep.CellModel.exists_degreeFunction_eq_unit
/--
info: 'TopComb.HomotopyRep.CellModel.exists_degreeFunction_eq_unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.exists_degreeFunction_eq_unit

#check @TopComb.HomotopyRep.CellModel.gHomotopyEquivalent_of_modEq
/--
info: 'TopComb.HomotopyRep.CellModel.gHomotopyEquivalent_of_modEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.gHomotopyEquivalent_of_modEq

#check @TopComb.HomotopyRep.HasLieDegrees.exists_linear_join
/--
info: 'TopComb.HomotopyRep.HasLieDegrees.exists_linear_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.HasLieDegrees.exists_linear_join

#check @TopComb.HomotopyRep.lieDegreeInvariant_injective
/--
info: 'TopComb.HomotopyRep.lieDegreeInvariant_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.lieDegreeInvariant_injective

#check @TopComb.HomotopyRep.CellModel.exists_gmap_of_condition
/--
info: 'TopComb.HomotopyRep.CellModel.exists_gmap_of_condition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.exists_gmap_of_condition

#check @TopComb.hasExtensionLifting_prod_disk
/--
info: 'TopComb.hasExtensionLifting_prod_disk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasExtensionLifting_prod_disk

#check @TopComb.GCWComplex.hasExtensionLifting_of_isotropy
/--
info: 'TopComb.GCWComplex.hasExtensionLifting_of_isotropy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCWComplex.hasExtensionLifting_of_isotropy

#check @TopComb.HomotopyRep.exists_isDimInvariant
/--
info: 'TopComb.HomotopyRep.exists_isDimInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.exists_isDimInvariant

#check @TopComb.RepSphere.weylRep
/--
info: 'TopComb.RepSphere.weylRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.weylRep

#check @TopComb.HomotopyRep.sphericalSpace_repSphere
/--
info: 'TopComb.HomotopyRep.sphericalSpace_repSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.sphericalSpace_repSphere

#check @TopComb.HomotopyRep.hasCellModel_repSphere
/--
info: 'TopComb.HomotopyRep.hasCellModel_repSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.hasCellModel_repSphere

#check @TopComb.HomotopyRep.linearTypes_le_cellModelTypes
/--
info: 'TopComb.HomotopyRep.linearTypes_le_cellModelTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.linearTypes_le_cellModelTypes

#check @TopComb.HomotopyRep.CellModel.exists_gmap_extension
/--
info: 'TopComb.HomotopyRep.CellModel.exists_gmap_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.exists_gmap_extension

#check @TopComb.HomotopyRep.CellModel.exists_gmap
/--
info: 'TopComb.HomotopyRep.CellModel.exists_gmap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.exists_gmap

#check @TopComb.HomotopyRep.CellModel.exists_section
/--
info: 'TopComb.HomotopyRep.CellModel.exists_section' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.exists_section

#check @TopComb.HomotopyRep.CellModel.gHomotopyEquivalent_of_isUnit
/--
info: 'TopComb.HomotopyRep.CellModel.gHomotopyEquivalent_of_isUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.gHomotopyEquivalent_of_isUnit

#check @TopComb.GCWComplex.hasExtensionLifting_fixedAbove
/--
info: 'TopComb.GCWComplex.hasExtensionLifting_fixedAbove' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCWComplex.hasExtensionLifting_fixedAbove

#check @TopComb.GCWComplex.hasExtensionLifting_singular
/--
info: 'TopComb.GCWComplex.hasExtensionLifting_singular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCWComplex.hasExtensionLifting_singular

#check @TopComb.ConductorUnitGroup
/--
info: 'TopComb.ConductorUnitGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConductorUnitGroup

#check @TopComb.ConductorUnitGroup.mk_eq_mk_iff
/--
info: 'TopComb.ConductorUnitGroup.mk_eq_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConductorUnitGroup.mk_eq_mk_iff

#check @TopComb.HomotopyRep.lieWeylIdeal
/--
info: 'TopComb.HomotopyRep.lieWeylIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.lieWeylIdeal

#check @TopComb.HomotopyRep.LiePicardGroup
/--
info: 'TopComb.HomotopyRep.LiePicardGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.LiePicardGroup

#check @TopComb.HomotopyRep.liePicardClass
/--
info: 'TopComb.HomotopyRep.liePicardClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.liePicardClass

#check @TopComb.HomotopyRep.liePicardClass_eq_iff
/--
info: 'TopComb.HomotopyRep.liePicardClass_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.liePicardClass_eq_iff

#check @TopComb.HomotopyRep.liePicardKernelEquiv
/--
info: 'TopComb.HomotopyRep.liePicardKernelEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.liePicardKernelEquiv

#check @TopComb.HomotopyRep.CellModel.isCoprime_degreeFunction_iff
/--
info: 'TopComb.HomotopyRep.CellModel.isCoprime_degreeFunction_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.isCoprime_degreeFunction_iff

#check @TopComb.HomotopyRep.CellModel.exists_isCoprime_degreeFunction
/--
info: 'TopComb.HomotopyRep.CellModel.exists_isCoprime_degreeFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.exists_isCoprime_degreeFunction

#check @TopComb.HomotopyRep.CellModel.exists_inverse_modEq
/--
info: 'TopComb.HomotopyRep.CellModel.exists_inverse_modEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.exists_inverse_modEq

#check @TopComb.GCellSystem.prodJoin
/--
info: 'TopComb.GCellSystem.prodJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellSystem.prodJoin

#check @TopComb.GCWComplex.exists_prodJoin
/--
info: 'TopComb.GCWComplex.exists_prodJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCWComplex.exists_prodJoin

#check @TopComb.HomotopyRep.SphericalSpace.degreeLocallyConstant
/--
info: 'TopComb.HomotopyRep.SphericalSpace.degreeLocallyConstant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.SphericalSpace.degreeLocallyConstant

#check @TopComb.HomotopyRep.CellModel.card_dvd_finsum_degreeFunction
/--
info: 'TopComb.HomotopyRep.CellModel.card_dvd_finsum_degreeFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.card_dvd_finsum_degreeFunction

#check @TopComb.HomotopyRep.CellModel.degreeLocallyConstant_mem_range_ghost
/--
info: 'TopComb.HomotopyRep.CellModel.degreeLocallyConstant_mem_range_ghost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.degreeLocallyConstant_mem_range_ghost

#check @TopComb.LieCongruences.modEq
/--
info: 'TopComb.LieCongruences.modEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruences.modEq

#check @TopComb.HomotopyRep.CellModel.selfDegree_eq_of_isTorusExtension
/--
info: 'TopComb.HomotopyRep.CellModel.selfDegree_eq_of_isTorusExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.selfDegree_eq_of_isTorusExtension

#check @TopComb.HomotopyRep.CellModel.associated_degreeFunction_of_isTorusExtension
/--
info: 'TopComb.HomotopyRep.CellModel.associated_degreeFunction_of_isTorusExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.associated_degreeFunction_of_isTorusExtension

#check @TopComb.HomotopyRep.CellModel.isCoprime_degreeFunction_iff_all
/--
info: 'TopComb.HomotopyRep.CellModel.isCoprime_degreeFunction_iff_all' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.isCoprime_degreeFunction_iff_all

#check @TopComb.HomotopyRep.CellModel.exists_isCoprime_degreeFunction_all
/--
info: 'TopComb.HomotopyRep.CellModel.exists_isCoprime_degreeFunction_all' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.exists_isCoprime_degreeFunction_all

#check @TopComb.HomotopyRep.CellModel.exists_inverse_modEq_all
/--
info: 'TopComb.HomotopyRep.CellModel.exists_inverse_modEq_all' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.exists_inverse_modEq_all

#check @TopComb.infinite_normalizerQuotient_of_torus
/--
info: 'TopComb.infinite_normalizerQuotient_of_torus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.infinite_normalizerQuotient_of_torus

#check @TopComb.HomotopyRep.CellModel.homotopic_of_isTorusExtension
/--
info: 'TopComb.HomotopyRep.CellModel.homotopic_of_isTorusExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.homotopic_of_isTorusExtension

#check @TopComb.HomotopyRep.weylDegree
/--
info: 'TopComb.HomotopyRep.weylDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.weylDegree

#check @TopComb.HomotopyRep.degreeFunction_mul_weylDegree
/--
info: 'TopComb.HomotopyRep.degreeFunction_mul_weylDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.degreeFunction_mul_weylDegree

#check @TopComb.HomotopyRep.CellModel.exists_weylMap_associated
/--
info: 'TopComb.HomotopyRep.CellModel.exists_weylMap_associated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.exists_weylMap_associated

#check @TopComb.HomotopyRep.CellModel.exists_weylMap_self
/--
info: 'TopComb.HomotopyRep.CellModel.exists_weylMap_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.exists_weylMap_self

#check @TopComb.HomotopyRep.CellModel.exists_dvd_degreeFunction_iff
/--
info: 'TopComb.HomotopyRep.CellModel.exists_dvd_degreeFunction_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.exists_dvd_degreeFunction_iff

#check @TopComb.HomotopyRep.CellModel.exists_homotopic_weylMap
/--
info: 'TopComb.HomotopyRep.CellModel.exists_homotopic_weylMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.exists_homotopic_weylMap

#check @TopComb.HomotopyRep.CellModel.exists_weylMap
/--
info: 'TopComb.HomotopyRep.CellModel.exists_weylMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.CellModel.exists_weylMap

#check @TopComb.HomotopyRep.lieDegreeInvariant_eq_zero_iff
/--
info: 'TopComb.HomotopyRep.lieDegreeInvariant_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.lieDegreeInvariant_eq_zero_iff
