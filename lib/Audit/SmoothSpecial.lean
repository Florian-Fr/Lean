module

import TopComb.TransformationGroups.SmoothSpecial.BoundaryPieces
import TopComb.TransformationGroups.SmoothSpecial.BoundaryStep
import TopComb.TransformationGroups.SmoothSpecial.ComparableSlices
import TopComb.TransformationGroups.SmoothSpecial.CosetMaps
import TopComb.TransformationGroups.SmoothSpecial.EquivalenceOver
import TopComb.TransformationGroups.SmoothSpecial.HalfSpaceLift
import TopComb.TransformationGroups.SmoothSpecial.InteriorPieces
import TopComb.TransformationGroups.SmoothSpecial.InteriorStep
import TopComb.TransformationGroups.SmoothSpecial.NormalForm
import TopComb.TransformationGroups.SmoothSpecial.OpenPieces
import TopComb.TransformationGroups.SmoothSpecial.OrbitCharts
import TopComb.TransformationGroups.SmoothSpecial.OrbitManifold
import TopComb.TransformationGroups.SmoothSpecial.OrbitMap
import TopComb.TransformationGroups.SmoothSpecial.PieceUnion
import TopComb.TransformationGroups.SmoothSpecial.RayMaps
import TopComb.TransformationGroups.SmoothSpecial.RigidOrthogonal
import TopComb.TransformationGroups.SmoothSpecial.Rigidity
import TopComb.TransformationGroups.SmoothSpecial.Scaling
import TopComb.TransformationGroups.SmoothSpecial.SelfEquivalences
import TopComb.TransformationGroups.SmoothSpecial.SliceLine
import TopComb.TransformationGroups.SmoothSpecial.SliceMaps
import TopComb.TransformationGroups.SmoothSpecial.SlicePieces
import TopComb.TransformationGroups.SmoothSpecial.SmoothClassification
import TopComb.TransformationGroups.SmoothSpecial.SmoothStructures
import TopComb.TransformationGroups.SmoothSpecial.SmoothTranslation
import TopComb.TransformationGroups.SmoothSpecial.SmoothingOver
import TopComb.TransformationGroups.SmoothSpecial.SpecialManifold
import TopComb.TransformationGroups.SmoothSpecial.SpecialPieces
import TopComb.TransformationGroups.SmoothSpecial.TopologicalSpecial
import TopComb.TransformationGroups.SmoothSpecial.TubeSlice

/-! # Axiom audit of the library: smooth special `G`-manifolds

Checks that the definitions and theorems of `TopComb/TransformationGroups/SmoothSpecial` on smooth
special `G`-manifolds (G. E. Bredon, *Introduction to Compact Transformation Groups*, Section VI.6)
depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
Run with `lake env lean -DwarningAsError=true Audit/SmoothSpecial.lean`. -/

/-! ## `BoundaryPieces` -/

#check TopComb.SmoothParam.isBoundaryPoint_iff
/-- info: 'TopComb.SmoothParam.isBoundaryPoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothParam.isBoundaryPoint_iff

#check TopComb.exists_boundaryCoordinates
/-- info: 'TopComb.exists_boundaryCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_boundaryCoordinates

#check TopComb.exists_isTopologicalSlice
/-- info: 'TopComb.exists_isTopologicalSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isTopologicalSlice

#check TopComb.exists_specialPiece_boundary
/-- info: 'TopComb.exists_specialPiece_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_specialPiece_boundary

/-! ## `BoundaryStep` -/

#check TopComb.exists_norm_cutoff
/-- info: 'TopComb.exists_norm_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_norm_cutoff

#check TopComb.IsSliceMap.exists_homogeneous
/-- info: 'TopComb.IsSliceMap.exists_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSliceMap.exists_homogeneous

#check TopComb.HasLinearConjugations
/-- info: 'TopComb.HasLinearConjugations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasLinearConjugations

#check TopComb.IsSliceMap.contMDiffOn_of_homogeneous
/-- info: 'TopComb.IsSliceMap.contMDiffOn_of_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSliceMap.contMDiffOn_of_homogeneous

#check TopComb.IsSliceMap.eq_of_ray
/-- info: 'TopComb.IsSliceMap.eq_of_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSliceMap.eq_of_ray

#check TopComb.IsSliceMap.exists_smooth
/-- info: 'TopComb.IsSliceMap.exists_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSliceMap.exists_smooth

/-! ## `ComparableSlices` -/

#check TopComb.HasLinearSphereConjugations
/-- info: 'TopComb.HasLinearSphereConjugations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasLinearSphereConjugations

#check TopComb.IsSphereTransitive.isSphereRep
/-- info: 'TopComb.IsSphereTransitive.isSphereRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSphereTransitive.isSphereRep

#check TopComb.HasCommonSlice
/-- info: 'TopComb.HasCommonSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasCommonSlice

#check TopComb.HasComparableSlices
/-- info: 'TopComb.HasComparableSlices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasComparableSlices

#check TopComb.IsProductSlice.congr_subgroup
/-- info: 'TopComb.IsProductSlice.congr_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.congr_subgroup

#check TopComb.IsProductSlice.isBoundaryPoint_iff
/-- info: 'TopComb.IsProductSlice.isBoundaryPoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.isBoundaryPoint_iff

#check TopComb.HasComparableSlices.exists_slices
/-- info: 'TopComb.HasComparableSlices.exists_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasComparableSlices.exists_slices

#check TopComb.HasComparableSlices.isLocallySmoothable
/-- info: 'TopComb.HasComparableSlices.isLocallySmoothable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasComparableSlices.isLocallySmoothable

#check TopComb.IsOrbitMap.sigmaCompactSpace
/-- info: 'TopComb.IsOrbitMap.sigmaCompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitMap.sigmaCompactSpace

#check TopComb.HasComparableSlices.exists_isSmoothNear
/-- info: 'TopComb.HasComparableSlices.exists_isSmoothNear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasComparableSlices.exists_isSmoothNear

#check TopComb.HasComparableSlices.exists_isSmoothNear_line
/-- info: 'TopComb.HasComparableSlices.exists_isSmoothNear_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasComparableSlices.exists_isSmoothNear_line

/-! ## `CosetMaps` -/

#check TopComb.SmoothModAt
/-- info: 'TopComb.SmoothModAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothModAt

#check TopComb.SmoothModAt.congr
/-- info: 'TopComb.SmoothModAt.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothModAt.congr

#check TopComb.SmoothModAt.continuousAt
/-- info: 'TopComb.SmoothModAt.continuousAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothModAt.continuousAt

#check TopComb.exists_smoothMod_homotopy
/-- info: 'TopComb.exists_smoothMod_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smoothMod_homotopy

#check TopComb.exists_pushIntoSubgroup
/-- info: 'TopComb.exists_pushIntoSubgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pushIntoSubgroup

#check TopComb.exists_pushIntoSubgroup_of_le
/-- info: 'TopComb.exists_pushIntoSubgroup_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pushIntoSubgroup_of_le

#check TopComb.exists_smooth_lift_sphere
/-- info: 'TopComb.exists_smooth_lift_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smooth_lift_sphere

/-! ## `EquivalenceOver` -/

#check TopComb.IsMapOver.bijective
/-- info: 'TopComb.IsMapOver.bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMapOver.bijective

#check TopComb.IsMapOver.stabilizer_eq_of_injective
/-- info: 'TopComb.IsMapOver.stabilizer_eq_of_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMapOver.stabilizer_eq_of_injective

#check TopComb.IsMapOver.stabilizer_eq
/-- info: 'TopComb.IsMapOver.stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMapOver.stabilizer_eq

#check TopComb.IsMapOver.continuous_leftInverse
/-- info: 'TopComb.IsMapOver.continuous_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMapOver.continuous_leftInverse

#check TopComb.IsProductSlice.contMDiffAt_leftInverse
/-- info: 'TopComb.IsProductSlice.contMDiffAt_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.contMDiffAt_leftInverse

#check TopComb.HasComparableSlices.contMDiffOn_leftInverse
/-- info: 'TopComb.HasComparableSlices.contMDiffOn_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasComparableSlices.contMDiffOn_leftInverse

/-! ## `HalfSpaceLift` -/

#check TopComb.Whitney.exists_contDiff_eventuallyEq
/-- info: 'TopComb.Whitney.exists_contDiff_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.exists_contDiff_eventuallyEq

#check TopComb.Whitney.IsHalfInverse
/-- info: 'TopComb.Whitney.IsHalfInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.IsHalfInverse

#check TopComb.Whitney.IsHalfInverse.pos
/-- info: 'TopComb.Whitney.IsHalfInverse.pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.IsHalfInverse.pos

#check TopComb.Whitney.IsHalfInverse.normSqMap_liftMap
/-- info: 'TopComb.Whitney.IsHalfInverse.normSqMap_liftMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.IsHalfInverse.normSqMap_liftMap

#check TopComb.Whitney.IsHalfInverse.liftMap_liftMap
/-- info: 'TopComb.Whitney.IsHalfInverse.liftMap_liftMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.IsHalfInverse.liftMap_liftMap

#check TopComb.Whitney.IsHalfInverse.contDiffOn_liftMap
/-- info: 'TopComb.Whitney.IsHalfInverse.contDiffOn_liftMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.IsHalfInverse.contDiffOn_liftMap

#check TopComb.Whitney.IsHalfInverse.fst_pos_of_leftInverse
/-- info: 'TopComb.Whitney.IsHalfInverse.fst_pos_of_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.IsHalfInverse.fst_pos_of_leftInverse

#check TopComb.Whitney.IsHalfInverse.of_inverse
/-- info: 'TopComb.Whitney.IsHalfInverse.of_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.IsHalfInverse.of_inverse

/-! ## `InteriorPieces` -/

#check TopComb.IsOrbitMap.locallyCompactSpace
/-- info: 'TopComb.IsOrbitMap.locallyCompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitMap.locallyCompactSpace

#check TopComb.IsOrbitMap.exists_section
/-- info: 'TopComb.IsOrbitMap.exists_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitMap.exists_section

#check TopComb.finrank_subgroupModelSpace_eq
/-- info: 'TopComb.finrank_subgroupModelSpace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_subgroupModelSpace_eq

#check TopComb.finrank_subgroupModelSpace_eq_of_orbitType
/-- info: 'TopComb.finrank_subgroupModelSpace_eq_of_orbitType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_subgroupModelSpace_eq_of_orbitType

#check TopComb.exists_specialPiece_interior
/-- info: 'TopComb.exists_specialPiece_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_specialPiece_interior

/-! ## `InteriorStep` -/

#check TopComb.IsSmoothableSlice
/-- info: 'TopComb.IsSmoothableSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothableSlice

#check TopComb.IsSphereRep.isSmoothableSlice
/-- info: 'TopComb.IsSphereRep.isSmoothableSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSphereRep.isSmoothableSlice

#check TopComb.IsProductSlice.isSmoothableSlice_of_subsingleton
/-- info: 'TopComb.IsProductSlice.isSmoothableSlice_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.isSmoothableSlice_of_subsingleton

/-! ## `NormalForm` -/

#check TopComb.IsProductSlice.comp
/-- info: 'TopComb.IsProductSlice.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.comp

#check TopComb.IsProductSlice.isOpen_range
/-- info: 'TopComb.IsProductSlice.isOpen_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.isOpen_range

#check TopComb.IsProductSlice.exists_coordinate_of_isOrbitMap
/-- info: 'TopComb.IsProductSlice.exists_coordinate_of_isOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.exists_coordinate_of_isOrbitMap

#check TopComb.IsProductSlice.exists_coordinate
/-- info: 'TopComb.IsProductSlice.exists_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.exists_coordinate

#check TopComb.IsProductSlice.exists_comp_interior
/-- info: 'TopComb.IsProductSlice.exists_comp_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.exists_comp_interior

#check TopComb.IsProductSlice.exists_comp_boundary
/-- info: 'TopComb.IsProductSlice.exists_comp_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.exists_comp_boundary

#check TopComb.IsSphereTransitive.exists_eq
/-- info: 'TopComb.IsSphereTransitive.exists_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSphereTransitive.exists_eq

#check TopComb.IsProductSlice.exists_normalForm
/-- info: 'TopComb.IsProductSlice.exists_normalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.exists_normalForm

#check TopComb.IsSpecialOrbitPoint.exists_normalForm
/-- info: 'TopComb.IsSpecialOrbitPoint.exists_normalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSpecialOrbitPoint.exists_normalForm

#check TopComb.IsRegularOrbitPoint.exists_normalForm
/-- info: 'TopComb.IsRegularOrbitPoint.exists_normalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRegularOrbitPoint.exists_normalForm

/-! ## `OpenPieces` -/

#check TopComb.isLocalDiffeomorphAt_of_section
/-- info: 'TopComb.isLocalDiffeomorphAt_of_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocalDiffeomorphAt_of_section

#check TopComb.contMDiffAt_of_comp_isLocalDiffeomorph
/-- info: 'TopComb.contMDiffAt_of_comp_isLocalDiffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffAt_of_comp_isLocalDiffeomorph

#check TopComb.IsProductSlice.isSmoothTube
/-- info: 'TopComb.IsProductSlice.isSmoothTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.isSmoothTube

#check TopComb.IsRigidSpecialOrbitPoint.of_isProductSlice
/-- info: 'TopComb.IsRigidSpecialOrbitPoint.of_isProductSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRigidSpecialOrbitPoint.of_isProductSlice

#check TopComb.IsRigidSpecialOrbitPoint.exists_isProductSlice
/-- info: 'TopComb.IsRigidSpecialOrbitPoint.exists_isProductSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRigidSpecialOrbitPoint.exists_isProductSlice

#check TopComb.IsProductSlice.exists_shrink
/-- info: 'TopComb.IsProductSlice.exists_shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.exists_shrink

#check TopComb.IsOpenPiece
/-- info: 'TopComb.IsOpenPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOpenPiece

#check TopComb.IsOpenPiece.stabilizer_eq
/-- info: 'TopComb.IsOpenPiece.stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOpenPiece.stabilizer_eq

#check TopComb.IsOpenPiece.isProductSlice
/-- info: 'TopComb.IsOpenPiece.isProductSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOpenPiece.isProductSlice

#check TopComb.IsOpenPiece.exists_isProductSlice
/-- info: 'TopComb.IsOpenPiece.exists_isProductSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOpenPiece.exists_isProductSlice

#check TopComb.IsOpenPiece.isRegularOrbitPoint_iff
/-- info: 'TopComb.IsOpenPiece.isRegularOrbitPoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOpenPiece.isRegularOrbitPoint_iff

#check TopComb.IsOpenPiece.isRigidSpecialOrbitPoint_iff
/-- info: 'TopComb.IsOpenPiece.isRigidSpecialOrbitPoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOpenPiece.isRigidSpecialOrbitPoint_iff

/-! ## `OrbitCharts` -/

#check TopComb.IsOrbitSpaceChart
/-- info: 'TopComb.IsOrbitSpaceChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitSpaceChart

#check TopComb.exists_isSmoothOrbitMap_of_isOrbitChart
/-- info: 'TopComb.exists_isSmoothOrbitMap_of_isOrbitChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isSmoothOrbitMap_of_isOrbitChart

#check TopComb.IsSmoothOrbitMap.contMDiff_of_comp_eq
/-- info: 'TopComb.IsSmoothOrbitMap.contMDiff_of_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothOrbitMap.contMDiff_of_comp_eq

/-! ## `OrbitManifold` -/

#check TopComb.splitFirst
/-- info: 'TopComb.splitFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splitFirst

#check TopComb.splitFirst_symm_apply
/-- info: 'TopComb.splitFirst_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splitFirst_symm_apply

#check TopComb.splitFirst_symm_apply_zero
/-- info: 'TopComb.splitFirst_symm_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splitFirst_symm_apply_zero

#check TopComb.splitFirst_apply_fst
/-- info: 'TopComb.splitFirst_apply_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splitFirst_apply_fst

#check TopComb.halfSpacePoint
/-- info: 'TopComb.halfSpacePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfSpacePoint

#check TopComb.continuous_halfSpacePoint
/-- info: 'TopComb.continuous_halfSpacePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_halfSpacePoint

#check TopComb.coe_halfSpacePoint
/-- info: 'TopComb.coe_halfSpacePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_halfSpacePoint

#check TopComb.splitFirst_halfSpacePoint
/-- info: 'TopComb.splitFirst_halfSpacePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splitFirst_halfSpacePoint

#check TopComb.splitFirst_nonneg
/-- info: 'TopComb.splitFirst_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splitFirst_nonneg

#check TopComb.halfSpacePoint_splitFirst
/-- info: 'TopComb.halfSpacePoint_splitFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfSpacePoint_splitFirst

#check TopComb.contMDiff_splitFirst
/-- info: 'TopComb.contMDiff_splitFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_splitFirst

#check TopComb.IsProductSlice.isOrbitChart_boundary
/-- info: 'TopComb.IsProductSlice.isOrbitChart_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.isOrbitChart_boundary

#check TopComb.IsProductSlice.isOrbitChart_interior
/-- info: 'TopComb.IsProductSlice.isOrbitChart_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.isOrbitChart_interior

#check TopComb.IsSpecialManifold.exists_isSmoothOrbitMap
/-- info: 'TopComb.IsSpecialManifold.exists_isSmoothOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSpecialManifold.exists_isSmoothOrbitMap

#check TopComb.IsOrbitSpaceChart.mem_maximalAtlas
/-- info: 'TopComb.IsOrbitSpaceChart.mem_maximalAtlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitSpaceChart.mem_maximalAtlas

#check TopComb.IsSpecialOrbitPoint.isBoundaryPoint
/-- info: 'TopComb.IsSpecialOrbitPoint.isBoundaryPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSpecialOrbitPoint.isBoundaryPoint

#check TopComb.IsRegularOrbitPoint.isInteriorPoint
/-- info: 'TopComb.IsRegularOrbitPoint.isInteriorPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRegularOrbitPoint.isInteriorPoint

#check TopComb.IsSpecialManifold.isBoundaryPoint_iff
/-- info: 'TopComb.IsSpecialManifold.isBoundaryPoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSpecialManifold.isBoundaryPoint_iff

#check TopComb.univBall_zero_nonneg_iff
/-- info: 'TopComb.univBall_zero_nonneg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.univBall_zero_nonneg_iff

#check TopComb.exists_smoothParam_chart
/-- info: 'TopComb.exists_smoothParam_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smoothParam_chart

#check TopComb.exists_smoothParam_boundary
/-- info: 'TopComb.exists_smoothParam_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smoothParam_boundary

#check TopComb.exists_smoothParam_interior
/-- info: 'TopComb.exists_smoothParam_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smoothParam_interior

/-! ## `OrbitMap` -/

#check TopComb.IsOrbitMap
/-- info: 'TopComb.IsOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitMap

#check TopComb.IsOrbitMap.continuous
/-- info: 'TopComb.IsOrbitMap.continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitMap.continuous

#check TopComb.IsOrbitMap.surjective
/-- info: 'TopComb.IsOrbitMap.surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitMap.surjective

#check TopComb.IsOrbitMap.map_smul
/-- info: 'TopComb.IsOrbitMap.map_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitMap.map_smul

#check TopComb.IsOrbitMap.exists_smul_eq
/-- info: 'TopComb.IsOrbitMap.exists_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitMap.exists_smul_eq

#check TopComb.isOrbitMap_quotientMk
/-- info: 'TopComb.isOrbitMap_quotientMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrbitMap_quotientMk

#check TopComb.IsSmoothOrbitMap
/-- info: 'TopComb.IsSmoothOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothOrbitMap

#check TopComb.contMDiffOn_iff_forall_dual
/-- info: 'TopComb.contMDiffOn_iff_forall_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffOn_iff_forall_dual

#check TopComb.IsSmoothOrbitMap.contMDiffOn_iff_comp
/-- info: 'TopComb.IsSmoothOrbitMap.contMDiffOn_iff_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothOrbitMap.contMDiffOn_iff_comp

#check TopComb.IsSmoothOrbitMap.contMDiff
/-- info: 'TopComb.IsSmoothOrbitMap.contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothOrbitMap.contMDiff

#check TopComb.SmoothParam
/-- info: 'TopComb.SmoothParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothParam

#check TopComb.SmoothParam.injOn
/-- info: 'TopComb.SmoothParam.injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothParam.injOn

#check TopComb.SmoothParam.right_inv
/-- info: 'TopComb.SmoothParam.right_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothParam.right_inv

#check TopComb.SmoothParam.invFun_mem
/-- info: 'TopComb.SmoothParam.invFun_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothParam.invFun_mem

#check TopComb.SmoothParam.isOpen_image_inter
/-- info: 'TopComb.SmoothParam.isOpen_image_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothParam.isOpen_image_inter

#check TopComb.SmoothParam.comp
/-- info: 'TopComb.SmoothParam.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothParam.comp

/-! ## `PieceUnion` -/

#check TopComb.exists_extendMap
/-- info: 'TopComb.exists_extendMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extendMap

#check TopComb.SpecialPiece.orbitMap
/-- info: 'TopComb.SpecialPiece.orbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpecialPiece.orbitMap

#check TopComb.SpecialPiece.isSmoothOrbitMap
/-- info: 'TopComb.SpecialPiece.isSmoothOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpecialPiece.isSmoothOrbitMap

#check TopComb.SpecialPiece.exists_transition_restrict
/-- info: 'TopComb.SpecialPiece.exists_transition_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpecialPiece.exists_transition_restrict

#check TopComb.SpecialPiece.exists_comparison
/-- info: 'TopComb.SpecialPiece.exists_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpecialPiece.exists_comparison

#check TopComb.SpecialPiece.exists_separating
/-- info: 'TopComb.SpecialPiece.exists_separating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpecialPiece.exists_separating

#check TopComb.SpecialPiece.nonempty_union
/-- info: 'TopComb.SpecialPiece.nonempty_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpecialPiece.nonempty_union

#check TopComb.SpecialPiece.nonempty_univ
/-- info: 'TopComb.SpecialPiece.nonempty_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpecialPiece.nonempty_univ

/-! ## `RayMaps` -/

#check TopComb.IsRayBase
/-- info: 'TopComb.IsRayBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRayBase

#check TopComb.IsRay
/-- info: 'TopComb.IsRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRay

#check TopComb.IsRayBase.smul_eq
/-- info: 'TopComb.IsRayBase.smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRayBase.smul_eq

#check TopComb.IsRayBase.coe_eq_of_smul_eq
/-- info: 'TopComb.IsRayBase.coe_eq_of_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRayBase.coe_eq_of_smul_eq

#check TopComb.IsRay.smul_eq_of_tendsto
/-- info: 'TopComb.IsRay.smul_eq_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRay.smul_eq_of_tendsto

#check TopComb.IsRayBase.continuousWithinAt_of_tendsto
/-- info: 'TopComb.IsRayBase.continuousWithinAt_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRayBase.continuousWithinAt_of_tendsto

#check TopComb.IsRayBase.continuousWithinAt_of_coe
/-- info: 'TopComb.IsRayBase.continuousWithinAt_of_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRayBase.continuousWithinAt_of_coe

#check TopComb.IsRay.continuousAt_coe
/-- info: 'TopComb.IsRay.continuousAt_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRay.continuousAt_coe

#check TopComb.IsRay.comp_level
/-- info: 'TopComb.IsRay.comp_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRay.comp_level

#check TopComb.IsRay.mem_of_tendsto
/-- info: 'TopComb.IsRay.mem_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRay.mem_of_tendsto

#check TopComb.IsRayBase.continuousWithinAt_congr
/-- info: 'TopComb.IsRayBase.continuousWithinAt_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRayBase.continuousWithinAt_congr

#check TopComb.exists_radius_cutoff
/-- info: 'TopComb.exists_radius_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_radius_cutoff

#check TopComb.IsRay.exists_push
/-- info: 'TopComb.IsRay.exists_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRay.exists_push

#check TopComb.IsRay.exists_smooth
/-- info: 'TopComb.IsRay.exists_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRay.exists_smooth

/-! ## `RigidOrthogonal` -/

#check TopComb.eq_cos_of_add_sub
/-- info: 'TopComb.eq_cos_of_add_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_cos_of_add_sub

#check TopComb.sphereReflection
/-- info: 'TopComb.sphereReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereReflection

#check TopComb.inner_eq_of_sphereReflection
/-- info: 'TopComb.inner_eq_of_sphereReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_eq_of_sphereReflection

#check TopComb.exists_linearMap_of_surjective
/-- info: 'TopComb.exists_linearMap_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_linearMap_of_surjective

#check TopComb.isRigidPair_of_surjective
/-- info: 'TopComb.isRigidPair_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isRigidPair_of_surjective

#check TopComb.isRigidPair_orthogonalStabilizer
/-- info: 'TopComb.isRigidPair_orthogonalStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isRigidPair_orthogonalStabilizer

/-! ## `Rigidity` -/

#check TopComb.IsProductSlice.mem_stabilizer_iff
/-- info: 'TopComb.IsProductSlice.mem_stabilizer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.mem_stabilizer_iff

#check TopComb.IsProductSlice.coe_mem_stabilizer_iff
/-- info: 'TopComb.IsProductSlice.coe_mem_stabilizer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.coe_mem_stabilizer_iff

#check TopComb.IsProductSlice.exists_unit_vector
/-- info: 'TopComb.IsProductSlice.exists_unit_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.exists_unit_vector

#check TopComb.IsRigidPair
/-- info: 'TopComb.IsRigidPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRigidPair

#check TopComb.IsSphereTransitive.exists_linearIsometryEquiv
/-- info: 'TopComb.IsSphereTransitive.exists_linearIsometryEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSphereTransitive.exists_linearIsometryEquiv

#check TopComb.conjElementHom
/-- info: 'TopComb.conjElementHom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjElementHom

#check TopComb.IsSphereTransitive.comp_conjElementHom
/-- info: 'TopComb.IsSphereTransitive.comp_conjElementHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSphereTransitive.comp_conjElementHom

#check TopComb.IsRigidPair.hasLinearSphereConjugations
/-- info: 'TopComb.IsRigidPair.hasLinearSphereConjugations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRigidPair.hasLinearSphereConjugations

#check TopComb.IsProductSlice.comp_linearIsometryEquiv
/-- info: 'TopComb.IsProductSlice.comp_linearIsometryEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.comp_linearIsometryEquiv

#check TopComb.IsLinearSpecialOrbitPoint
/-- info: 'TopComb.IsLinearSpecialOrbitPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearSpecialOrbitPoint

#check TopComb.IsLinearSpecialManifold
/-- info: 'TopComb.IsLinearSpecialManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearSpecialManifold

#check TopComb.IsLinearSpecialOrbitPoint.isSpecialOrbitPoint
/-- info: 'TopComb.IsLinearSpecialOrbitPoint.isSpecialOrbitPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearSpecialOrbitPoint.isSpecialOrbitPoint

#check TopComb.IsLinearSpecialManifold.isSpecialManifold
/-- info: 'TopComb.IsLinearSpecialManifold.isSpecialManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearSpecialManifold.isSpecialManifold

#check TopComb.IsLinearSpecialManifold.hasComparableSlices
/-- info: 'TopComb.IsLinearSpecialManifold.hasComparableSlices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearSpecialManifold.hasComparableSlices

#check TopComb.IsRigidSpecialOrbitPoint
/-- info: 'TopComb.IsRigidSpecialOrbitPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRigidSpecialOrbitPoint

#check TopComb.IsRigidSpecialManifold
/-- info: 'TopComb.IsRigidSpecialManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRigidSpecialManifold

#check TopComb.IsRigidSpecialOrbitPoint.isLinearSpecialOrbitPoint
/-- info: 'TopComb.IsRigidSpecialOrbitPoint.isLinearSpecialOrbitPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRigidSpecialOrbitPoint.isLinearSpecialOrbitPoint

#check TopComb.IsRigidSpecialManifold.isLinearSpecialManifold
/-- info: 'TopComb.IsRigidSpecialManifold.isLinearSpecialManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRigidSpecialManifold.isLinearSpecialManifold

#check TopComb.IsSpecialOrbitPoint.exists_isProductSlice_of_eq
/-- info: 'TopComb.IsSpecialOrbitPoint.exists_isProductSlice_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSpecialOrbitPoint.exists_isProductSlice_of_eq

#check TopComb.IsMapOver.hasComparableSlices
/-- info: 'TopComb.IsMapOver.hasComparableSlices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMapOver.hasComparableSlices

#check TopComb.IsRigidSpecialManifold.exists_isDiffeoOver
/-- info: 'TopComb.IsRigidSpecialManifold.exists_isDiffeoOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRigidSpecialManifold.exists_isDiffeoOver

#check TopComb.IsLinearSpecialManifold.bijective_forgetSmooth
/-- info: 'TopComb.IsLinearSpecialManifold.bijective_forgetSmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearSpecialManifold.bijective_forgetSmooth

/-! ## `Scaling` -/

#check TopComb.scaleMap
/-- info: 'TopComb.scaleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.scaleMap

#check TopComb.scaleMap_of_ne
/-- info: 'TopComb.scaleMap_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.scaleMap_of_ne

#check TopComb.scaleMap_zero_eq
/-- info: 'TopComb.scaleMap_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.scaleMap_zero_eq

#check TopComb.IsProductSlice.smul_eq_smul_of_scaled
/-- info: 'TopComb.IsProductSlice.smul_eq_smul_of_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.smul_eq_smul_of_scaled

#check TopComb.contMDiffAt_scaleMap
/-- info: 'TopComb.contMDiffAt_scaleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffAt_scaleMap

#check TopComb.continuousAt_scaleMap
/-- info: 'TopComb.continuousAt_scaleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousAt_scaleMap

#check TopComb.scaleMap_one
/-- info: 'TopComb.scaleMap_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.scaleMap_one

#check TopComb.tendsto_scaleMap_line
/-- info: 'TopComb.tendsto_scaleMap_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tendsto_scaleMap_line

#check TopComb.scaleMap_smul
/-- info: 'TopComb.scaleMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.scaleMap_smul

#check TopComb.exists_scaleMap_eq
/-- info: 'TopComb.exists_scaleMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_scaleMap_eq

#check TopComb.exists_scaleMap_zero
/-- info: 'TopComb.exists_scaleMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_scaleMap_zero

#check TopComb.IsSphereRep.smoothModAt
/-- info: 'TopComb.IsSphereRep.smoothModAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSphereRep.smoothModAt

/-! ## `SelfEquivalences` -/

#check TopComb.IsHomeoOver
/-- info: 'TopComb.IsHomeoOver' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHomeoOver

#check TopComb.IsDiffeoOver
/-- info: 'TopComb.IsDiffeoOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiffeoOver

#check TopComb.IsDiffeoOver.isHomeoOver
/-- info: 'TopComb.IsDiffeoOver.isHomeoOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiffeoOver.isHomeoOver

#check TopComb.IsIsotopicOver
/-- info: 'TopComb.IsIsotopicOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsIsotopicOver

#check TopComb.IsSmoothlyIsotopicOver
/-- info: 'TopComb.IsSmoothlyIsotopicOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothlyIsotopicOver

#check TopComb.IsSmoothlyIsotopicOver.isIsotopicOver
/-- info: 'TopComb.IsSmoothlyIsotopicOver.isIsotopicOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothlyIsotopicOver.isIsotopicOver

#check TopComb.IsIsotopicOver.refl
/-- info: 'TopComb.IsIsotopicOver.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsIsotopicOver.refl

#check TopComb.IsIsotopicOver.symm
/-- info: 'TopComb.IsIsotopicOver.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsIsotopicOver.symm

#check TopComb.IsIsotopicOver.trans
/-- info: 'TopComb.IsIsotopicOver.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsIsotopicOver.trans

#check TopComb.exists_smooth_clamp
/-- info: 'TopComb.exists_smooth_clamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smooth_clamp

#check TopComb.IsSmoothlyIsotopicOver.of_line
/-- info: 'TopComb.IsSmoothlyIsotopicOver.of_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothlyIsotopicOver.of_line

#check TopComb.IsSmoothlyIsotopicOver.refl
/-- info: 'TopComb.IsSmoothlyIsotopicOver.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothlyIsotopicOver.refl

#check TopComb.IsSmoothlyIsotopicOver.exists_line
/-- info: 'TopComb.IsSmoothlyIsotopicOver.exists_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothlyIsotopicOver.exists_line

#check TopComb.IsSmoothlyIsotopicOver.symm
/-- info: 'TopComb.IsSmoothlyIsotopicOver.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothlyIsotopicOver.symm

#check TopComb.IsSmoothlyIsotopicOver.trans
/-- info: 'TopComb.IsSmoothlyIsotopicOver.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothlyIsotopicOver.trans

#check TopComb.homeoOverSetoid
/-- info: 'TopComb.homeoOverSetoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homeoOverSetoid

#check TopComb.diffeoOverSetoid
/-- info: 'TopComb.diffeoOverSetoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diffeoOverSetoid

#check TopComb.HomeoOverClasses
/-- info: 'TopComb.HomeoOverClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomeoOverClasses

#check TopComb.DiffeoOverClasses
/-- info: 'TopComb.DiffeoOverClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiffeoOverClasses

#check TopComb.forgetSmooth
/-- info: 'TopComb.forgetSmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forgetSmooth

#check TopComb.IsHomeoOver.of_isMapOver
/-- info: 'TopComb.IsHomeoOver.of_isMapOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHomeoOver.of_isMapOver

#check TopComb.HasComparableSlices.isDiffeoOver
/-- info: 'TopComb.HasComparableSlices.isDiffeoOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasComparableSlices.isDiffeoOver

#check TopComb.HasComparableSlices.exists_isDiffeoOver
/-- info: 'TopComb.HasComparableSlices.exists_isDiffeoOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasComparableSlices.exists_isDiffeoOver

#check TopComb.HasComparableSlices.isSmoothlyIsotopicOver
/-- info: 'TopComb.HasComparableSlices.isSmoothlyIsotopicOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasComparableSlices.isSmoothlyIsotopicOver

#check TopComb.HasComparableSlices.bijective_forgetSmooth
/-- info: 'TopComb.HasComparableSlices.bijective_forgetSmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasComparableSlices.bijective_forgetSmooth

/-! ## `SliceLine` -/

#check TopComb.trivialMulActionReal
/-- info: 'TopComb.trivialMulActionReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialMulActionReal

#check TopComb.smul_prod_real
/-- info: 'TopComb.smul_prod_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_prod_real

#check TopComb.IsOrbitMap.prod_real
/-- info: 'TopComb.IsOrbitMap.prod_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitMap.prod_real

#check TopComb.contMDiffSMul_prod_real
/-- info: 'TopComb.contMDiffSMul_prod_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffSMul_prod_real

#check TopComb.sliceLine
/-- info: 'TopComb.sliceLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sliceLine

#check TopComb.IsProductSlice.sliceLine
/-- info: 'TopComb.IsProductSlice.sliceLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.sliceLine

#check TopComb.IsProductSlice.isLocallySmoothable_and_line
/-- info: 'TopComb.IsProductSlice.isLocallySmoothable_and_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.isLocallySmoothable_and_line

/-! ## `SliceMaps` -/

#check TopComb.IsSphereRep
/-- info: 'TopComb.IsSphereRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSphereRep

#check TopComb.IsSphereRep.isClosed_left
/-- info: 'TopComb.IsSphereRep.isClosed_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSphereRep.isClosed_left

#check TopComb.IsSphereRep.exists_smul_norm
/-- info: 'TopComb.IsSphereRep.exists_smul_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSphereRep.exists_smul_norm

#check TopComb.IsSphereRep.mem_of_smul_smul_eq
/-- info: 'TopComb.IsSphereRep.mem_of_smul_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSphereRep.mem_of_smul_smul_eq

#check TopComb.IsSphereRep.smul_smul_eq_of_mem
/-- info: 'TopComb.IsSphereRep.smul_smul_eq_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSphereRep.smul_smul_eq_of_mem

#check TopComb.IsSphereRep.isRayBase
/-- info: 'TopComb.IsSphereRep.isRayBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSphereRep.isRayBase

#check TopComb.IsSliceMap
/-- info: 'TopComb.IsSliceMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSliceMap

#check TopComb.IsSliceMap.mem_normalizer
/-- info: 'TopComb.IsSliceMap.mem_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSliceMap.mem_normalizer

#check TopComb.IsSliceMap.mem_normalizer_zero
/-- info: 'TopComb.IsSliceMap.mem_normalizer_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSliceMap.mem_normalizer_zero

#check TopComb.IsSliceMap.exists_isRay
/-- info: 'TopComb.IsSliceMap.exists_isRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSliceMap.exists_isRay

#check TopComb.IsRay.exists_isSliceMap
/-- info: 'TopComb.IsRay.exists_isSliceMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRay.exists_isSliceMap

/-! ## `SlicePieces` -/

#check TopComb.IsTopologicalSlice
/-- info: 'TopComb.IsTopologicalSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTopologicalSlice

#check TopComb.IsProductSlice.exists_tubeMap
/-- info: 'TopComb.IsProductSlice.exists_tubeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.exists_tubeMap

#check TopComb.IsProductSlice.nonempty_specialPiece
/-- info: 'TopComb.IsProductSlice.nonempty_specialPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.nonempty_specialPiece

/-! ## `SmoothClassification` -/

#check TopComb.IsSpecialManifold.eventually_orbitTypeOf_eq
/-- info: 'TopComb.IsSpecialManifold.eventually_orbitTypeOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSpecialManifold.eventually_orbitTypeOf_eq

#check TopComb.IsRigidSpecialManifold.isRigidTopologicalSpecial
/-- info: 'TopComb.IsRigidSpecialManifold.isRigidTopologicalSpecial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRigidSpecialManifold.isRigidTopologicalSpecial

#check TopComb.SmoothSpecialOver
/-- info: 'TopComb.SmoothSpecialOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothSpecialOver

#check TopComb.TopologicalSpecialOver
/-- info: 'TopComb.TopologicalSpecialOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalSpecialOver

#check TopComb.smoothSpecialSetoid
/-- info: 'TopComb.smoothSpecialSetoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smoothSpecialSetoid

#check TopComb.topologicalSpecialSetoid
/-- info: 'TopComb.topologicalSpecialSetoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topologicalSpecialSetoid

#check TopComb.SmoothSpecialClasses
/-- info: 'TopComb.SmoothSpecialClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothSpecialClasses

#check TopComb.TopologicalSpecialClasses
/-- info: 'TopComb.TopologicalSpecialClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalSpecialClasses

#check TopComb.SmoothSpecialOver.toTopological
/-- info: 'TopComb.SmoothSpecialOver.toTopological' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothSpecialOver.toTopological

#check TopComb.forgetSmoothSpecial
/-- info: 'TopComb.forgetSmoothSpecial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forgetSmoothSpecial

#check TopComb.bijective_forgetSmoothSpecial
/-- info: 'TopComb.bijective_forgetSmoothSpecial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_forgetSmoothSpecial

/-! ## `SmoothStructures` -/

#check TopComb.frequently_isInteriorPoint
/-- info: 'TopComb.frequently_isInteriorPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frequently_isInteriorPoint

#check TopComb.IsProductSlice.orbitTypeOf_eq_iff
/-- info: 'TopComb.IsProductSlice.orbitTypeOf_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.orbitTypeOf_eq_iff

#check TopComb.IsSpecialOrbitPoint.not_eventually
/-- info: 'TopComb.IsSpecialOrbitPoint.not_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSpecialOrbitPoint.not_eventually

#check TopComb.IsRigidTopologicalSpecial.exists_smoothStructure
/-- info: 'TopComb.IsRigidTopologicalSpecial.exists_smoothStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRigidTopologicalSpecial.exists_smoothStructure

/-! ## `SmoothTranslation` -/

#check TopComb.hasLinearConjugations_iff
/-- info: 'TopComb.hasLinearConjugations_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasLinearConjugations_iff

#check TopComb.hasLinearSphereConjugations_of_isSmoothDiskBundleMap
/-- info: 'TopComb.hasLinearSphereConjugations_of_isSmoothDiskBundleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasLinearSphereConjugations_of_isSmoothDiskBundleMap

/-! ## `SmoothingOver` -/

#check TopComb.IsMapOver
/-- info: 'TopComb.IsMapOver' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMapOver

#check TopComb.IsSmoothNear
/-- info: 'TopComb.IsSmoothNear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothNear

#check TopComb.IsSmoothNear.mono
/-- info: 'TopComb.IsSmoothNear.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothNear.mono

#check TopComb.isSmoothNear_empty
/-- info: 'TopComb.isSmoothNear_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothNear_empty

#check TopComb.isSmoothNear_iff_forall
/-- info: 'TopComb.isSmoothNear_iff_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothNear_iff_forall

#check TopComb.IsSmoothNear.congr
/-- info: 'TopComb.IsSmoothNear.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothNear.congr

#check TopComb.isSmoothNear_univ_iff
/-- info: 'TopComb.isSmoothNear_univ_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothNear_univ_iff

#check TopComb.IsLocallySmoothable
/-- info: 'TopComb.IsLocallySmoothable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmoothable

#check TopComb.IsProductSlice.isLocallySmoothable
/-- info: 'TopComb.IsProductSlice.isLocallySmoothable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.isLocallySmoothable

#check TopComb.IsMapOver.exists_isSmoothNear_isCompact
/-- info: 'TopComb.IsMapOver.exists_isSmoothNear_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMapOver.exists_isSmoothNear_isCompact

#check TopComb.IsMapOver.exists_isSmoothNear
/-- info: 'TopComb.IsMapOver.exists_isSmoothNear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMapOver.exists_isSmoothNear

#check TopComb.IsLocallySmoothable.mono
/-- info: 'TopComb.IsLocallySmoothable.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmoothable.mono

#check TopComb.IsMapOver.exists_isSmoothNear_of_boundary
/-- info: 'TopComb.IsMapOver.exists_isSmoothNear_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMapOver.exists_isSmoothNear_of_boundary

/-! ## `SpecialManifold` -/

#check TopComb.specialDistribMulAction
/-- info: 'TopComb.specialDistribMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialDistribMulAction

#check TopComb.specialDistribMulAction_smul
/-- info: 'TopComb.specialDistribMulAction_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.specialDistribMulAction_smul

#check TopComb.IsSphereTransitive
/-- info: 'TopComb.IsSphereTransitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSphereTransitive

#check TopComb.isSmoothSubgroupAction_special
/-- info: 'TopComb.isSmoothSubgroupAction_special' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothSubgroupAction_special

#check TopComb.IsRegularOrbitPoint
/-- info: 'TopComb.IsRegularOrbitPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRegularOrbitPoint

#check TopComb.IsSpecialOrbitPoint
/-- info: 'TopComb.IsSpecialOrbitPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSpecialOrbitPoint

#check TopComb.IsSpecialManifold
/-- info: 'TopComb.IsSpecialManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSpecialManifold

#check TopComb.IsSmoothTube.exists_section
/-- info: 'TopComb.IsSmoothTube.exists_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.exists_section

#check TopComb.IsSmoothTube.exists_smul_eq
/-- info: 'TopComb.IsSmoothTube.exists_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.exists_smul_eq

#check TopComb.IsSmoothTube.isProductSlice
/-- info: 'TopComb.IsSmoothTube.isProductSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.isProductSlice

#check TopComb.IsSpecialOrbitPoint.exists_isProductSlice
/-- info: 'TopComb.IsSpecialOrbitPoint.exists_isProductSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSpecialOrbitPoint.exists_isProductSlice

#check TopComb.IsRegularOrbitPoint.exists_isProductSlice
/-- info: 'TopComb.IsRegularOrbitPoint.exists_isProductSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRegularOrbitPoint.exists_isProductSlice

/-! ## `SpecialPieces` -/

#check TopComb.opensMulAction
/-- info: 'TopComb.opensMulAction' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.opensMulAction

#check TopComb.isOpenPiece_opens
/-- info: 'TopComb.isOpenPiece_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenPiece_opens

#check TopComb.contMDiffSMul_opens
/-- info: 'TopComb.contMDiffSMul_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffSMul_opens

#check TopComb.SpecialPiece
/-- info: 'TopComb.SpecialPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpecialPiece

#check TopComb.SpecialPiece.mem
/-- info: 'TopComb.SpecialPiece.mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpecialPiece.mem

#check TopComb.SpecialPiece.exists_eq
/-- info: 'TopComb.SpecialPiece.exists_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpecialPiece.exists_eq

#check TopComb.SpecialPiece.restrict
/-- info: 'TopComb.SpecialPiece.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpecialPiece.restrict

#check TopComb.SpecialPiece.changeEmbedding
/-- info: 'TopComb.SpecialPiece.changeEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpecialPiece.changeEmbedding

#check TopComb.SpecialPiece.nonempty_iUnion
/-- info: 'TopComb.SpecialPiece.nonempty_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpecialPiece.nonempty_iUnion

#check TopComb.SpecialPiece.nonempty_iUnion_of_disjoint
/-- info: 'TopComb.SpecialPiece.nonempty_iUnion_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpecialPiece.nonempty_iUnion_of_disjoint

/-! ## `TopologicalSpecial` -/

#check TopComb.IsRigidTopologicalSpecial
/-- info: 'TopComb.IsRigidTopologicalSpecial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRigidTopologicalSpecial

#check TopComb.exists_smoothStructure_of_local
/-- info: 'TopComb.exists_smoothStructure_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smoothStructure_of_local

/-! ## `TubeSlice` -/

#check TopComb.IsProductSlice
/-- info: 'TopComb.IsProductSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice

#check TopComb.IsProductSlice.snd_eq
/-- info: 'TopComb.IsProductSlice.snd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.snd_eq

#check TopComb.IsProductSlice.exists_lift
/-- info: 'TopComb.IsProductSlice.exists_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.exists_lift

#check TopComb.IsProductSlice.contMDiff_smul
/-- info: 'TopComb.IsProductSlice.contMDiff_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.contMDiff_smul

#check TopComb.IsProductSlice.isOpenMap_smul
/-- info: 'TopComb.IsProductSlice.isOpenMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.isOpenMap_smul

#check TopComb.IsProductSlice.isOpen_saturation
/-- info: 'TopComb.IsProductSlice.isOpen_saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.isOpen_saturation

#check TopComb.IsProductSlice.contMDiffAt_of_comp_smul
/-- info: 'TopComb.IsProductSlice.contMDiffAt_of_comp_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.contMDiffAt_of_comp_smul

#check TopComb.IsProductSlice.contMDiffAt_of_comp
/-- info: 'TopComb.IsProductSlice.contMDiffAt_of_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.contMDiffAt_of_comp

#check TopComb.IsProductSlice.exists_equivariant_map
/-- info: 'TopComb.IsProductSlice.exists_equivariant_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsProductSlice.exists_equivariant_map
