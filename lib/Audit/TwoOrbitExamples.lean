module

import TopComb.TransformationGroups.TwoOrbitExamples.LocalComparison
import TopComb.TransformationGroups.TwoOrbitExamples.UnitaryManifold
import TopComb.TransformationGroups.TwoOrbitExamples.CrossSections
import TopComb.TransformationGroups.TwoOrbitExamples.SigmaInvariant
import TopComb.TransformationGroups.TwoOrbitExamples.SigmaClassification
import TopComb.TransformationGroups.TwoOrbitExamples.PullbackSpaces
import TopComb.TransformationGroups.TwoOrbitExamples.SigmaPullback
import TopComb.TransformationGroups.TwoOrbitExamples.UnitaryTorusBundle
import TopComb.TransformationGroups.TwoOrbitExamples.UnitaryRealization
import TopComb.TransformationGroups.TwoOrbitExamples.SingularBundle
import TopComb.TransformationGroups.TwoOrbitExamples.QuaternionicGroup
import TopComb.TransformationGroups.TwoOrbitExamples.QuaternionicDisk
import TopComb.TransformationGroups.TwoOrbitExamples.QuaternionicSphere
import TopComb.TransformationGroups.TwoOrbitExamples.QuaternionicRealization
import TopComb.TransformationGroups.TwoOrbitExamples.CechSphereDegree
import TopComb.TransformationGroups.TwoOrbitExamples.QuaternionicGluing
import TopComb.TransformationGroups.TwoOrbitExamples.QuaternionicTorus
import TopComb.TransformationGroups.TwoOrbitExamples.QuaternionicTorusBundle
import TopComb.TransformationGroups.TwoOrbitExamples.HomogeneousPairs

/-! # Axiom audit of the library: Examples V.5.2 and V.6.3 of Bredon's book

Prints the statements of `TopComb/TransformationGroups/TwoOrbitExamples/` and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/TwoOrbitExamples.lean`.

The statements belong to G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), Example V.5.2 (pp. 251–252: `U(n)`-spaces over `D³` and `Sp(n)`-spaces over `D⁵`)
and Example V.6.3 (pp. 257–260: `O(n)`-spaces over `D²`). -/

/-! ### `LocalComparison` -/

#check TopComb.SpaceOver.equivalent_of_sections
/-- info: 'TopComb.SpaceOver.equivalent_of_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.equivalent_of_sections

#check TopComb.equivalent_restrict_of_contractible
/-- info: 'TopComb.equivalent_restrict_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivalent_restrict_of_contractible

#check TopComb.BoundaryCollar.isOpen_image_onI
/-- info: 'TopComb.BoundaryCollar.isOpen_image_onI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isOpen_image_onI

#check TopComb.SpaceOver.hasCylinderSections_collarPart
/-- info: 'TopComb.SpaceOver.hasCylinderSections_collarPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.hasCylinderSections_collarPart

#check TopComb.exists_equivalent_restrict_collar
/-- info: 'TopComb.exists_equivalent_restrict_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivalent_restrict_collar

#check TopComb.exists_equivalent_restrict_of_collar
/-- info: 'TopComb.exists_equivalent_restrict_of_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivalent_restrict_of_collar

#check TopComb.IsLocallySmooth.of_locally_equivalent
/-- info: 'TopComb.IsLocallySmooth.of_locally_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.of_locally_equivalent

#check TopComb.Cech.IsLocallyEuclidean.of_locally_equivalent
/-- info: 'TopComb.Cech.IsLocallyEuclidean.of_locally_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLocallyEuclidean.of_locally_equivalent

/-! ### `UnitaryManifold` -/

#check TopComb.isLocallySmooth_of_unitSphere
/-- info: 'TopComb.isLocallySmooth_of_unitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallySmooth_of_unitSphere

#check TopComb.isLocallyEuclidean_unitSphere
/-- info: 'TopComb.isLocallyEuclidean_unitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclidean_unitSphere

#check TopComb.isPreconnected_fixedPointsNormalizer_unitary
/-- info: 'TopComb.isPreconnected_fixedPointsNormalizer_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_fixedPointsNormalizer_unitary

#check TopComb.unitaryPairRep_apply
/-- info: 'TopComb.unitaryPairRep_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryPairRep_apply

#check TopComb.norm_unitaryPairRep
/-- info: 'TopComb.norm_unitaryPairRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_unitaryPairRep

#check TopComb.continuous_unitaryPairRep
/-- info: 'TopComb.continuous_unitaryPairRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_unitaryPairRep

#check TopComb.isLocallySmooth_unitarySphere
/-- info: 'TopComb.isLocallySmooth_unitarySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallySmooth_unitarySphere

#check TopComb.isLocallyEuclidean_unitarySphere
/-- info: 'TopComb.isLocallyEuclidean_unitarySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclidean_unitarySphere

#check TopComb.exists_equivalent_restrict_unitarySphere
/-- info: 'TopComb.exists_equivalent_restrict_unitarySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivalent_restrict_unitarySphere

#check TopComb.unitaryOverDisk_isLocallySmooth
/-- info: 'TopComb.unitaryOverDisk_isLocallySmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryOverDisk_isLocallySmooth

#check TopComb.unitaryOverDisk_isLocallyEuclidean
/-- info: 'TopComb.unitaryOverDisk_isLocallyEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryOverDisk_isLocallyEuclidean

/-! ### `CrossSections` -/

#check TopComb.BoundaryCollar.exists_glued_map
/-- info: 'TopComb.BoundaryCollar.exists_glued_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_glued_map

#check TopComb.SpaceOver.IsCrossSection.equivalent
/-- info: 'TopComb.SpaceOver.IsCrossSection.equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.IsCrossSection.equivalent

#check TopComb.conj_mem_iff_of_coset_eq
/-- info: 'TopComb.conj_mem_iff_of_coset_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conj_mem_iff_of_coset_eq

#check TopComb.exists_isCrossSection_ofReduction
/-- info: 'TopComb.exists_isCrossSection_ofReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isCrossSection_ofReduction

#check TopComb.SpaceOver.IsCrossSection.exists_ofReduction_equivalent
/-- info: 'TopComb.SpaceOver.IsCrossSection.exists_ofReduction_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.IsCrossSection.exists_ofReduction_equivalent

/-! ### `SigmaInvariant` -/

#check TopComb.halfDiskCoord_diskPiece
/-- info: 'TopComb.halfDiskCoord_diskPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfDiskCoord_diskPiece

#check TopComb.continuous_diskPiece
/-- info: 'TopComb.continuous_diskPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_diskPiece

#check TopComb.continuous_reAngle
/-- info: 'TopComb.continuous_reAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_reAngle

#check TopComb.diskPiece_of_im_eq_zero
/-- info: 'TopComb.diskPiece_of_im_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskPiece_of_im_eq_zero

#check TopComb.sigmaSection_of_le
/-- info: 'TopComb.sigmaSection_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaSection_of_le

#check TopComb.sigmaSection_of_ge
/-- info: 'TopComb.sigmaSection_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaSection_of_ge

#check TopComb.sigmaSpaceOver_proj_sigmaSection
/-- info: 'TopComb.sigmaSpaceOver_proj_sigmaSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaSpaceOver_proj_sigmaSection

#check TopComb.stabilizer_diskPiece
/-- info: 'TopComb.stabilizer_diskPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_diskPiece

#check TopComb.stabilizer_sigmaSection_of_lt
/-- info: 'TopComb.stabilizer_sigmaSection_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_sigmaSection_of_lt

#check TopComb.mem_stabilizer_sigmaSection_of_ge
/-- info: 'TopComb.mem_stabilizer_sigmaSection_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_stabilizer_sigmaSection_of_ge

#check TopComb.circleDegree_halfTurnPower
/-- info: 'TopComb.circleDegree_halfTurnPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleDegree_halfTurnPower

#check TopComb.circle_eq_exp_reAngle
/-- info: 'TopComb.circle_eq_exp_reAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circle_eq_exp_reAngle

#check TopComb.circle_mul_exp_reAngle_of_le
/-- info: 'TopComb.circle_mul_exp_reAngle_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circle_mul_exp_reAngle_of_le

#check TopComb.circleMapDegree_sigmaBoundaryMap
/-- info: 'TopComb.circleMapDegree_sigmaBoundaryMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleMapDegree_sigmaBoundaryMap

#check TopComb.orthogonalCircle_angleCoset
/-- info: 'TopComb.orthogonalCircle_angleCoset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalCircle_angleCoset

#check TopComb.sigmaBoundaryMap_of_le
/-- info: 'TopComb.sigmaBoundaryMap_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaBoundaryMap_of_le

#check TopComb.sigmaBoundaryMap_of_ge
/-- info: 'TopComb.sigmaBoundaryMap_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaBoundaryMap_of_ge

#check TopComb.isCrossSection_sigmaSection
/-- info: 'TopComb.isCrossSection_sigmaSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCrossSection_sigmaSection

/-! ### `SigmaClassification` -/

#check TopComb.restrict_regular_equivalent_regularSpaceOver
/-- info: 'TopComb.restrict_regular_equivalent_regularSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restrict_regular_equivalent_regularSpaceOver

#check TopComb.diskOrbitStructure_bottom
/-- info: 'TopComb.diskOrbitStructure_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskOrbitStructure_bottom

#check TopComb.orthogonalOverDisk_isProper
/-- info: 'TopComb.orthogonalOverDisk_isProper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalOverDisk_isProper

#check TopComb.exists_equivalent_restrict_sigmaSpace
/-- info: 'TopComb.exists_equivalent_restrict_sigmaSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivalent_restrict_sigmaSpace

#check TopComb.orthogonalOverDisk_isLocallyEuclidean
/-- info: 'TopComb.orthogonalOverDisk_isLocallyEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalOverDisk_isLocallyEuclidean

#check TopComb.isLocallySmooth_roundSphere
/-- info: 'TopComb.isLocallySmooth_roundSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallySmooth_roundSphere

#check TopComb.orthogonalOverDisk_isLocallySmooth
/-- info: 'TopComb.orthogonalOverDisk_isLocallySmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalOverDisk_isLocallySmooth

#check TopComb.secondClassification_orthogonal_sigma
/-- info: 'TopComb.secondClassification_orthogonal_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondClassification_orthogonal_sigma

/-! ### `PullbackSpaces` -/

#check TopComb.SpaceOver.apply_fst
/-- info: 'TopComb.SpaceOver.apply_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.apply_fst

#check TopComb.SpaceOver.pullback_proj
/-- info: 'TopComb.SpaceOver.pullback_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.pullback_proj

#check TopComb.SpaceOver.pullbackMap_apply
/-- info: 'TopComb.SpaceOver.pullbackMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.pullbackMap_apply

#check TopComb.SpaceOver.IsCrossSection.pullback
/-- info: 'TopComb.SpaceOver.IsCrossSection.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.IsCrossSection.pullback

/-! ### `SigmaPullback` -/

#check TopComb.equivalent_of_natAbs_circleMapDegree_eq
/-- info: 'TopComb.equivalent_of_natAbs_circleMapDegree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivalent_of_natAbs_circleMapDegree_eq

#check TopComb.coe_diskPow
/-- info: 'TopComb.coe_diskPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_diskPow

#check TopComb.norm_diskPow_eq_one_iff
/-- info: 'TopComb.norm_diskPow_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_diskPow_eq_one_iff

#check TopComb.diskOrbitStructure_diskPow
/-- info: 'TopComb.diskOrbitStructure_diskPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskOrbitStructure_diskPow

#check TopComb.forall_ne_diskCollar_iff
/-- info: 'TopComb.forall_ne_diskCollar_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_ne_diskCollar_iff

#check TopComb.sigmaSpaceOver_pullback_equivalent
/-- info: 'TopComb.sigmaSpaceOver_pullback_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaSpaceOver_pullback_equivalent

#check TopComb.diskPow_diskRotation
/-- info: 'TopComb.diskPow_diskRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskPow_diskRotation

#check TopComb.exists_circleRoots_ne_one
/-- info: 'TopComb.exists_circleRoots_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_circleRoots_ne_one

#check TopComb.SpaceOver.exists_homeomorph_fiber
/-- info: 'TopComb.SpaceOver.exists_homeomorph_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.exists_homeomorph_fiber

#check TopComb.exists_cyclic_action_sigmaSpace
/-- info: 'TopComb.exists_cyclic_action_sigmaSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cyclic_action_sigmaSpace

/-! ### `UnitaryTorusBundle` -/

#check TopComb.fixedPoints_isotropy
/-- info: 'TopComb.fixedPoints_isotropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_isotropy

#check TopComb.commute_circleU_torus
/-- info: 'TopComb.commute_circleU_torus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.commute_circleU_torus

#check TopComb.coe_circle_smul
/-- info: 'TopComb.coe_circle_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_circle_smul

#check TopComb.circle_smul_eq_self
/-- info: 'TopComb.circle_smul_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circle_smul_eq_self

#check TopComb.coe_unitaryTorusProj
/-- info: 'TopComb.coe_unitaryTorusProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_unitaryTorusProj

#check TopComb.unitaryTorusProj_eq_iff
/-- info: 'TopComb.unitaryTorusProj_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryTorusProj_eq_iff

#check TopComb.exists_smul_fixedPoints_eq
/-- info: 'TopComb.exists_smul_fixedPoints_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_fixedPoints_eq

#check TopComb.unitaryTorusProj_surjective
/-- info: 'TopComb.unitaryTorusProj_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryTorusProj_surjective

#check TopComb.compactSpace_fixedPoints_unitaryTorus
/-- info: 'TopComb.compactSpace_fixedPoints_unitaryTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_fixedPoints_unitaryTorus

#check TopComb.hasEquivariantCharts_unitaryTorusProj
/-- info: 'TopComb.hasEquivariantCharts_unitaryTorusProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEquivariantCharts_unitaryTorusProj

#check TopComb.nonempty_fixedPoints_unitarySphere_homeomorph
/-- info: 'TopComb.nonempty_fixedPoints_unitarySphere_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_fixedPoints_unitarySphere_homeomorph

#check TopComb.isIntCohomologySphere_sphereThree
/-- info: 'TopComb.isIntCohomologySphere_sphereThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIntCohomologySphere_sphereThree

#check TopComb.fixedPoints_unitaryTorus_sphere_tfae
/-- info: 'TopComb.fixedPoints_unitaryTorus_sphere_tfae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_unitaryTorus_sphere_tfae

#check TopComb.isQuotientMap_torusExtension
/-- info: 'TopComb.isQuotientMap_torusExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isQuotientMap_torusExtension

#check TopComb.torusExtension_eq_iff
/-- info: 'TopComb.torusExtension_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.torusExtension_eq_iff

/-! ### `UnitaryRealization` -/

#check TopComb.circlePower_zero
/-- info: 'TopComb.circlePower_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circlePower_zero

#check TopComb.norm_circlePower
/-- info: 'TopComb.norm_circlePower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_circlePower

#check TopComb.continuous_circlePower
/-- info: 'TopComb.continuous_circlePower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_circlePower

#check TopComb.circlePower_coe
/-- info: 'TopComb.circlePower_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circlePower_coe

#check TopComb.norm_spacePower
/-- info: 'TopComb.norm_spacePower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_spacePower

#check TopComb.continuous_spacePower
/-- info: 'TopComb.continuous_spacePower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_spacePower

#check TopComb.spacePower_hemispherePoint
/-- info: 'TopComb.spacePower_hemispherePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spacePower_hemispherePoint

#check TopComb.diskTwoPower_circleToDisk
/-- info: 'TopComb.diskTwoPower_circleToDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskTwoPower_circleToDisk

#check TopComb.diskOrbitType_diskThreePower
/-- info: 'TopComb.diskOrbitType_diskThreePower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskOrbitType_diskThreePower

#check TopComb.HemisphereSections.exists_power
/-- info: 'TopComb.HemisphereSections.exists_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HemisphereSections.exists_power

#check TopComb.clutchingDegree_pullback_power
/-- info: 'TopComb.clutchingDegree_pullback_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.clutchingDegree_pullback_power

#check TopComb.exists_spaceOver_clutchingDegree_eq
/-- info: 'TopComb.exists_spaceOver_clutchingDegree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_spaceOver_clutchingDegree_eq

/-! ### `SingularBundle` -/

#check TopComb.SpaceOver.exists_fixedPoints_trivialization
/-- info: 'TopComb.SpaceOver.exists_fixedPoints_trivialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.exists_fixedPoints_trivialization

#check TopComb.SpaceOver.exists_fixedPoints_homotopy
/-- info: 'TopComb.SpaceOver.exists_fixedPoints_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.exists_fixedPoints_homotopy

#check TopComb.continuous_productTopPoint
/-- info: 'TopComb.continuous_productTopPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_productTopPoint

#check TopComb.topBase_productTopPoint
/-- info: 'TopComb.topBase_productTopPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topBase_productTopPoint

#check TopComb.stabilizer_productTopPoint
/-- info: 'TopComb.stabilizer_productTopPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_productTopPoint

#check TopComb.eq_smul_productTopPoint
/-- info: 'TopComb.eq_smul_productTopPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_smul_productTopPoint

#check TopComb.attachingOrbitRel_of_homotopy
/-- info: 'TopComb.attachingOrbitRel_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.attachingOrbitRel_of_homotopy

#check TopComb.equivalent_iff_singularPart_equivalent
/-- info: 'TopComb.equivalent_iff_singularPart_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivalent_iff_singularPart_equivalent

/-! ### `QuaternionicGroup` -/

#check TopComb.QuatUnitary.star_mul
/-- info: 'TopComb.QuatUnitary.star_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatUnitary.star_mul

#check TopComb.QuatUnitary.mul_star
/-- info: 'TopComb.QuatUnitary.mul_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatUnitary.mul_star

#check TopComb.QuatUnitary.inv_mulVec
/-- info: 'TopComb.QuatUnitary.inv_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatUnitary.inv_mulVec

#check TopComb.QuatUnitary.mulVec_inv
/-- info: 'TopComb.QuatUnitary.mulVec_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatUnitary.mulVec_inv

#check TopComb.QuatUnitary.mul_mulVec
/-- info: 'TopComb.QuatUnitary.mul_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatUnitary.mul_mulVec

#check TopComb.QuatUnitary.star_mulVec_dotProduct
/-- info: 'TopComb.QuatUnitary.star_mulVec_dotProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatUnitary.star_mulVec_dotProduct

#check TopComb.star_dotProduct_self
/-- info: 'TopComb.star_dotProduct_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.star_dotProduct_self

#check TopComb.star_dotProduct_self_eq_iff
/-- info: 'TopComb.star_dotProduct_self_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.star_dotProduct_self_eq_iff

#check TopComb.QuatUnitary.sum_norm_sq
/-- info: 'TopComb.QuatUnitary.sum_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatUnitary.sum_norm_sq

#check TopComb.QuatUnitary.norm_apply_le
/-- info: 'TopComb.QuatUnitary.norm_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatUnitary.norm_apply_le

#check TopComb.isFiniteDimRealLieGroup_of_faithful
/-- info: 'TopComb.isFiniteDimRealLieGroup_of_faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteDimRealLieGroup_of_faithful

#check TopComb.isFiniteDimRealLieGroup_quatUnitary
/-- info: 'TopComb.isFiniteDimRealLieGroup_quatUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteDimRealLieGroup_quatUnitary

#check TopComb.quatOuter_mulVec
/-- info: 'TopComb.quatOuter_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatOuter_mulVec

#check TopComb.quatOuter_mul
/-- info: 'TopComb.quatOuter_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatOuter_mul

#check TopComb.conjTranspose_quatOuter
/-- info: 'TopComb.conjTranspose_quatOuter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjTranspose_quatOuter

#check TopComb.quatOuter_combine
/-- info: 'TopComb.quatOuter_combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatOuter_combine

#check TopComb.exists_quatUnitary_mulVec_eq
/-- info: 'TopComb.exists_quatUnitary_mulVec_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_quatUnitary_mulVec_eq

#check TopComb.exists_quatUnitary_pair
/-- info: 'TopComb.exists_quatUnitary_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_quatUnitary_pair

#check TopComb.mem_quatVecStab
/-- info: 'TopComb.mem_quatVecStab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_quatVecStab

#check TopComb.isClosed_quatVecStab
/-- info: 'TopComb.isClosed_quatVecStab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_quatVecStab

#check TopComb.quatVecStab_map_conj
/-- info: 'TopComb.quatVecStab_map_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatVecStab_map_conj

#check TopComb.quatStabTwo_le_one
/-- info: 'TopComb.quatStabTwo_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatStabTwo_le_one

#check TopComb.isClosed_quatStabOne
/-- info: 'TopComb.isClosed_quatStabOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_quatStabOne

#check TopComb.isClosed_quatStabTwo
/-- info: 'TopComb.isClosed_quatStabTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_quatStabTwo

#check TopComb.apply_of_mem_quatVecStab
/-- info: 'TopComb.apply_of_mem_quatVecStab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apply_of_mem_quatVecStab

#check TopComb.quatDiag_mulVec
/-- info: 'TopComb.quatDiag_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatDiag_mulVec

#check TopComb.continuous_quatDiag
/-- info: 'TopComb.continuous_quatDiag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_quatDiag

#check TopComb.quatDiag_mem
/-- info: 'TopComb.quatDiag_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatDiag_mem

#check TopComb.apply_eq_zero_of_quatDiag_mem
/-- info: 'TopComb.apply_eq_zero_of_quatDiag_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apply_eq_zero_of_quatDiag_mem

#check TopComb.quatStabTwo_le_iff
/-- info: 'TopComb.quatStabTwo_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatStabTwo_le_iff

#check TopComb.continuous_quatU
/-- info: 'TopComb.continuous_quatU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_quatU

#check TopComb.quatU_mulVec
/-- info: 'TopComb.quatU_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatU_mulVec

#check TopComb.quatU_mulVec_single
/-- info: 'TopComb.quatU_mulVec_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatU_mulVec_single

#check TopComb.mulVec_single_quat
/-- info: 'TopComb.mulVec_single_quat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulVec_single_quat

#check TopComb.quatU_mem_iff
/-- info: 'TopComb.quatU_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatU_mem_iff

#check TopComb.single_quat_apply
/-- info: 'TopComb.single_quat_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.single_quat_apply

#check TopComb.quatStabOne_le_single
/-- info: 'TopComb.quatStabOne_le_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatStabOne_le_single

#check TopComb.quatVecStab_single
/-- info: 'TopComb.quatVecStab_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatVecStab_single

#check TopComb.stabilizer_quatU_smul
/-- info: 'TopComb.stabilizer_quatU_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_quatU_smul

#check TopComb.existsUnique_quatU_smul
/-- info: 'TopComb.existsUnique_quatU_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_quatU_smul

#check TopComb.finrank_quat_pair
/-- info: 'TopComb.finrank_quat_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_quat_pair

#check TopComb.quatCosetVec_mk
/-- info: 'TopComb.quatCosetVec_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatCosetVec_mk

#check TopComb.continuous_quatCosetVec
/-- info: 'TopComb.continuous_quatCosetVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_quatCosetVec

#check TopComb.quatCosetVec_injective
/-- info: 'TopComb.quatCosetVec_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatCosetVec_injective

#check TopComb.exists_quatFixedHomeomorph
/-- info: 'TopComb.exists_quatFixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_quatFixedHomeomorph

/-! ### `QuaternionicDisk` -/

#check TopComb.two_le_finrank_quaternion
/-- info: 'TopComb.two_le_finrank_quaternion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_le_finrank_quaternion

#check TopComb.homotopic_one_of_extends
/-- info: 'TopComb.homotopic_one_of_extends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_one_of_extends

#check TopComb.homotopic_mul_quatSphere
/-- info: 'TopComb.homotopic_mul_quatSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_mul_quatSphere

#check TopComb.finrank_quat_prod_real
/-- info: 'TopComb.finrank_quat_prod_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_quat_prod_real

#check TopComb.diskFiveCollar_bottom
/-- info: 'TopComb.diskFiveCollar_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskFiveCollar_bottom

#check TopComb.mem_range_diskFiveCollar_bottom
/-- info: 'TopComb.mem_range_diskFiveCollar_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_diskFiveCollar_bottom

#check TopComb.hasCoveringDimLE_unitInterval_prod_sphereFour
/-- info: 'TopComb.hasCoveringDimLE_unitInterval_prod_sphereFour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_unitInterval_prod_sphereFour

#check TopComb.quatDiskOrbitType_bottom
/-- info: 'TopComb.quatDiskOrbitType_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatDiskOrbitType_bottom

#check TopComb.quatDiskOrbitType_onI_zero
/-- info: 'TopComb.quatDiskOrbitType_onI_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatDiskOrbitType_onI_zero

#check TopComb.quatDiskOrbitType_of_notMem
/-- info: 'TopComb.quatDiskOrbitType_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatDiskOrbitType_of_notMem

#check TopComb.quatHeight_sq
/-- info: 'TopComb.quatHeight_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatHeight_sq

#check TopComb.quatHeight_nonneg
/-- info: 'TopComb.quatHeight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatHeight_nonneg

#check TopComb.continuous_quatHeight
/-- info: 'TopComb.continuous_quatHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_quatHeight

#check TopComb.quatHeight_coe
/-- info: 'TopComb.quatHeight_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatHeight_coe

#check TopComb.norm_quatHemiPoint
/-- info: 'TopComb.norm_quatHemiPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_quatHemiPoint

#check TopComb.quatHemisphere_injective
/-- info: 'TopComb.quatHemisphere_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatHemisphere_injective

#check TopComb.isClosedEmbedding_quatHemisphere
/-- info: 'TopComb.isClosedEmbedding_quatHemisphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedEmbedding_quatHemisphere

#check TopComb.quatHemisphere_quatToBall
/-- info: 'TopComb.quatHemisphere_quatToBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatHemisphere_quatToBall

#check TopComb.exists_quatSphere_of_hemisphere_eq
/-- info: 'TopComb.exists_quatSphere_of_hemisphere_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_quatSphere_of_hemisphere_eq

#check TopComb.range_quatHemisphere_union
/-- info: 'TopComb.range_quatHemisphere_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_quatHemisphere_union

#check TopComb.quatCoord_smul
/-- info: 'TopComb.quatCoord_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatCoord_smul

#check TopComb.quatCoord_eq_iff
/-- info: 'TopComb.quatCoord_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatCoord_eq_iff

#check TopComb.nonempty_quatSections
/-- info: 'TopComb.nonempty_quatSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_quatSections

#check TopComb.QuatSections.isQuatRelated
/-- info: 'TopComb.QuatSections.isQuatRelated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatSections.isQuatRelated

#check TopComb.QuatSections.clutching_smul
/-- info: 'TopComb.QuatSections.clutching_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatSections.clutching_smul

#check TopComb.QuatSections.clutching_eq_iff
/-- info: 'TopComb.QuatSections.clutching_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatSections.clutching_eq_iff

#check TopComb.QuatSections.homotopic_clutching
/-- info: 'TopComb.QuatSections.homotopic_clutching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatSections.homotopic_clutching

#check TopComb.QuatSections.clutching_map
/-- info: 'TopComb.QuatSections.clutching_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatSections.clutching_map

#check TopComb.quatClutchingDegree_eq
/-- info: 'TopComb.quatClutchingDegree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatClutchingDegree_eq

#check TopComb.quatClutchingDegree_eq_of_equivalent
/-- info: 'TopComb.quatClutchingDegree_eq_of_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatClutchingDegree_eq_of_equivalent

#check TopComb.exists_equivariantMap_quatHemisphere
/-- info: 'TopComb.exists_equivariantMap_quatHemisphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantMap_quatHemisphere

#check TopComb.equivalent_of_quatClutchingDegree_eq
/-- info: 'TopComb.equivalent_of_quatClutchingDegree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivalent_of_quatClutchingDegree_eq

#check TopComb.equivalent_iff_quatClutchingDegree_eq
/-- info: 'TopComb.equivalent_iff_quatClutchingDegree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivalent_iff_quatClutchingDegree_eq

#check TopComb.quatOverDisk_equivalent_iff
/-- info: 'TopComb.quatOverDisk_equivalent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatOverDisk_equivalent_iff

/-! ### `QuaternionicSphere` -/

#check TopComb.QuatPairs.norm_sq
/-- info: 'TopComb.QuatPairs.norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairs.norm_sq

#check TopComb.QuatPairs.continuous_col
/-- info: 'TopComb.QuatPairs.continuous_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairs.continuous_col

#check TopComb.finrank_quatPairs
/-- info: 'TopComb.finrank_quatPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_quatPairs

#check TopComb.quatPairRep_col
/-- info: 'TopComb.quatPairRep_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatPairRep_col

#check TopComb.norm_quatPairRep
/-- info: 'TopComb.norm_quatPairRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_quatPairRep

#check TopComb.continuous_quatPairRep
/-- info: 'TopComb.continuous_quatPairRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_quatPairRep

#check TopComb.QuatPairSphere.ext_col
/-- info: 'TopComb.QuatPairSphere.ext_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.ext_col

#check TopComb.QuatPairSphere.sum_norm_sq
/-- info: 'TopComb.QuatPairSphere.sum_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.sum_norm_sq

#check TopComb.QuatPairSphere.continuous_col
/-- info: 'TopComb.QuatPairSphere.continuous_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.continuous_col

#check TopComb.QuatPairSphere.col_smul
/-- info: 'TopComb.QuatPairSphere.col_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.col_smul

#check TopComb.QuatPairSphere.col_mk_zero
/-- info: 'TopComb.QuatPairSphere.col_mk_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.col_mk_zero

#check TopComb.QuatPairSphere.col_mk_one
/-- info: 'TopComb.QuatPairSphere.col_mk_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.col_mk_one

#check TopComb.QuatPairSphere.stabilizer_eq
/-- info: 'TopComb.QuatPairSphere.stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.stabilizer_eq

#check TopComb.QuatPairSphere.norm_star_dotProduct_sq_le
/-- info: 'TopComb.QuatPairSphere.norm_star_dotProduct_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.norm_star_dotProduct_sq_le

#check TopComb.QuatPairSphere.norm_basePoint_le
/-- info: 'TopComb.QuatPairSphere.norm_basePoint_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.norm_basePoint_le

#check TopComb.QuatPairSphere.continuous_base
/-- info: 'TopComb.QuatPairSphere.continuous_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.continuous_base

#check TopComb.QuatPairSphere.base_smul
/-- info: 'TopComb.QuatPairSphere.base_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.base_smul

#check TopComb.QuatPairSphere.exists_smul_eq
/-- info: 'TopComb.QuatPairSphere.exists_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.exists_smul_eq

#check TopComb.QuatPairSphere.sum_norm_sq_single
/-- info: 'TopComb.QuatPairSphere.sum_norm_sq_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.sum_norm_sq_single

#check TopComb.QuatPairSphere.stabilizer_row
/-- info: 'TopComb.QuatPairSphere.stabilizer_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.stabilizer_row

#check TopComb.QuatPairSphere.quatU_smul_row
/-- info: 'TopComb.QuatPairSphere.quatU_smul_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.quatU_smul_row

#check TopComb.QuatPairSphere.basePoint_row
/-- info: 'TopComb.QuatPairSphere.basePoint_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.basePoint_row

#check TopComb.QuatPairSphere.coeff_sq
/-- info: 'TopComb.QuatPairSphere.coeff_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.coeff_sq

#check TopComb.QuatPairSphere.coeff_pos
/-- info: 'TopComb.QuatPairSphere.coeff_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.coeff_pos

#check TopComb.QuatPairSphere.continuous_coeff
/-- info: 'TopComb.QuatPairSphere.continuous_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.continuous_coeff

#check TopComb.QuatPairSphere.norm_coe_coeff_sq
/-- info: 'TopComb.QuatPairSphere.norm_coe_coeff_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.norm_coe_coeff_sq

#check TopComb.QuatPairSphere.norm_smul_coeff_sq
/-- info: 'TopComb.QuatPairSphere.norm_smul_coeff_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.norm_smul_coeff_sq

#check TopComb.QuatPairSphere.norm_up
/-- info: 'TopComb.QuatPairSphere.norm_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.norm_up

#check TopComb.QuatPairSphere.norm_down
/-- info: 'TopComb.QuatPairSphere.norm_down' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.norm_down

#check TopComb.QuatPairSphere.continuous_row
/-- info: 'TopComb.QuatPairSphere.continuous_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.continuous_row

#check TopComb.QuatPairSphere.continuous_coe_coeff
/-- info: 'TopComb.QuatPairSphere.continuous_coe_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.continuous_coe_coeff

#check TopComb.QuatPairSphere.continuous_smul_coeff
/-- info: 'TopComb.QuatPairSphere.continuous_smul_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.continuous_smul_coeff

#check TopComb.QuatPairSphere.two_smul_coeff_mul
/-- info: 'TopComb.QuatPairSphere.two_smul_coeff_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.two_smul_coeff_mul

#check TopComb.QuatPairSphere.basePoint_upSection
/-- info: 'TopComb.QuatPairSphere.basePoint_upSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.basePoint_upSection

#check TopComb.QuatPairSphere.basePoint_downSection
/-- info: 'TopComb.QuatPairSphere.basePoint_downSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.basePoint_downSection

#check TopComb.QuatPairSphere.stabilizer_upSection
/-- info: 'TopComb.QuatPairSphere.stabilizer_upSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.stabilizer_upSection

#check TopComb.QuatPairSphere.stabilizer_downSection
/-- info: 'TopComb.QuatPairSphere.stabilizer_downSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.stabilizer_downSection

#check TopComb.QuatPairSphere.quatU_smul_upSection
/-- info: 'TopComb.QuatPairSphere.quatU_smul_upSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.quatU_smul_upSection

#check TopComb.QuatPairSphere.coe_quat_ne_zero
/-- info: 'TopComb.QuatPairSphere.coe_quat_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.coe_quat_ne_zero

#check TopComb.QuatPairSphere.exists_center
/-- info: 'TopComb.QuatPairSphere.exists_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.exists_center

#check TopComb.QuatPairSphere.exists_boundary
/-- info: 'TopComb.QuatPairSphere.exists_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.exists_boundary

#check TopComb.QuatPairSphere.exists_orbitType
/-- info: 'TopComb.QuatPairSphere.exists_orbitType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatPairSphere.exists_orbitType

#check TopComb.quatSphereSpaceOver_proj
/-- info: 'TopComb.quatSphereSpaceOver_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatSphereSpaceOver_proj

#check TopComb.diskFiveCollar_onI_zero_eq_iff
/-- info: 'TopComb.diskFiveCollar_onI_zero_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskFiveCollar_onI_zero_eq_iff

#check TopComb.clutching_quatSphereSections
/-- info: 'TopComb.clutching_quatSphereSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.clutching_quatSphereSections

#check TopComb.quatClass_quatSphere
/-- info: 'TopComb.quatClass_quatSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatClass_quatSphere

#check TopComb.isLocallySmooth_quatPairSphere
/-- info: 'TopComb.isLocallySmooth_quatPairSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallySmooth_quatPairSphere

#check TopComb.isLocallyEuclidean_quatPairSphere
/-- info: 'TopComb.isLocallyEuclidean_quatPairSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclidean_quatPairSphere

#check TopComb.isPreconnected_fixedPointsNormalizer_quat
/-- info: 'TopComb.isPreconnected_fixedPointsNormalizer_quat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_fixedPointsNormalizer_quat

#check TopComb.exists_equivalent_restrict_quatSphere
/-- info: 'TopComb.exists_equivalent_restrict_quatSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivalent_restrict_quatSphere

#check TopComb.quatOverDisk_isLocallySmooth
/-- info: 'TopComb.quatOverDisk_isLocallySmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatOverDisk_isLocallySmooth

#check TopComb.quatOverDisk_isLocallyEuclidean
/-- info: 'TopComb.quatOverDisk_isLocallyEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatOverDisk_isLocallyEuclidean

/-! ### `QuaternionicRealization` -/

#check TopComb.QuatSections.proj_coeUp
/-- info: 'TopComb.QuatSections.proj_coeUp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatSections.proj_coeUp

#check TopComb.QuatSections.proj_coeDown
/-- info: 'TopComb.QuatSections.proj_coeDown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatSections.proj_coeDown

#check TopComb.QuatSections.stabilizer_coeUp
/-- info: 'TopComb.QuatSections.stabilizer_coeUp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatSections.stabilizer_coeUp

#check TopComb.QuatSections.stabilizer_coeDown
/-- info: 'TopComb.QuatSections.stabilizer_coeDown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatSections.stabilizer_coeDown

#check TopComb.QuatSections.clutching_smul_coeUp
/-- info: 'TopComb.QuatSections.clutching_smul_coeUp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuatSections.clutching_smul_coeUp

#check TopComb.continuous_quatDirection
/-- info: 'TopComb.continuous_quatDirection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_quatDirection

#check TopComb.quatRadial_of_ne
/-- info: 'TopComb.quatRadial_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatRadial_of_ne

#check TopComb.quatRadial_zero
/-- info: 'TopComb.quatRadial_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatRadial_zero

#check TopComb.norm_quatRadial
/-- info: 'TopComb.norm_quatRadial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_quatRadial

#check TopComb.continuous_quatRadial
/-- info: 'TopComb.continuous_quatRadial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_quatRadial

#check TopComb.quatRadial_coe
/-- info: 'TopComb.quatRadial_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatRadial_coe

#check TopComb.quatBallRadial_quatToBall
/-- info: 'TopComb.quatBallRadial_quatToBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatBallRadial_quatToBall

#check TopComb.norm_toLp_quat_congr
/-- info: 'TopComb.norm_toLp_quat_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_toLp_quat_congr

#check TopComb.quatDiskOrbitType_diskFiveRadial
/-- info: 'TopComb.quatDiskOrbitType_diskFiveRadial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatDiskOrbitType_diskFiveRadial

#check TopComb.diskFiveRadial_hemiPoint
/-- info: 'TopComb.diskFiveRadial_hemiPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskFiveRadial_hemiPoint

#check TopComb.quatClass_pullbackRadial
/-- info: 'TopComb.quatClass_pullbackRadial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatClass_pullbackRadial

#check TopComb.exists_quatClass_eq
/-- info: 'TopComb.exists_quatClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_quatClass_eq

#check TopComb.sphereDegree_inv_quatSphere
/-- info: 'TopComb.sphereDegree_inv_quatSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereDegree_inv_quatSphere

#check TopComb.coe_reflectDiskFive
/-- info: 'TopComb.coe_reflectDiskFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_reflectDiskFive

#check TopComb.quatDiskOrbitType_reflectDiskFive
/-- info: 'TopComb.quatDiskOrbitType_reflectDiskFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatDiskOrbitType_reflectDiskFive

#check TopComb.SpaceOver.quatReflect_proj
/-- info: 'TopComb.SpaceOver.quatReflect_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.quatReflect_proj

#check TopComb.quatClass_quatReflect
/-- info: 'TopComb.quatClass_quatReflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatClass_quatReflect

#check TopComb.natAbs_quatClass_eq_one_iff
/-- info: 'TopComb.natAbs_quatClass_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natAbs_quatClass_eq_one_iff

/-! ### `CechSphereDegree` -/

#check TopComb.Cech.singularIntIso_naturality
/-- info: 'TopComb.Cech.singularIntIso_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.singularIntIso_naturality

#check TopComb.Cech.bijective_sphere_cechToInt
/-- info: 'TopComb.Cech.bijective_sphere_cechToInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_sphere_cechToInt

#check TopComb.Cech.intPull_eq_sphereDegree_smul
/-- info: 'TopComb.Cech.intPull_eq_sphereDegree_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.intPull_eq_sphereDegree_smul

#check TopComb.Cech.nonempty_sphere_intCohomologyEquiv
/-- info: 'TopComb.Cech.nonempty_sphere_intCohomologyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_sphere_intCohomologyEquiv

#check TopComb.Cech.natAbs_sphereDegree_eq_one
/-- info: 'TopComb.Cech.natAbs_sphereDegree_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.natAbs_sphereDegree_eq_one

/-! ### `QuaternionicGluing` -/

#check TopComb.homotopic_quatTorusCore
/-- info: 'TopComb.homotopic_quatTorusCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_quatTorusCore

#check TopComb.exists_eq_intPull_quatSnd
/-- info: 'TopComb.exists_eq_intPull_quatSnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_intPull_quatSnd

#check TopComb.SolidQuatTori.isClosedEmbedding_up
/-- info: 'TopComb.SolidQuatTori.isClosedEmbedding_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SolidQuatTori.isClosedEmbedding_up

#check TopComb.SolidQuatTori.isClosedEmbedding_down
/-- info: 'TopComb.SolidQuatTori.isClosedEmbedding_down' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SolidQuatTori.isClosedEmbedding_down

#check TopComb.SolidQuatTori.bijective_interMap
/-- info: 'TopComb.SolidQuatTori.bijective_interMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SolidQuatTori.bijective_interMap

#check TopComb.SolidQuatTori.exists_eq_sub
/-- info: 'TopComb.SolidQuatTori.exists_eq_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SolidQuatTori.exists_eq_sub

#check TopComb.SolidQuatTori.natAbs_eq_one
/-- info: 'TopComb.SolidQuatTori.natAbs_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SolidQuatTori.natAbs_eq_one

/-! ### `QuaternionicTorus` -/

#check TopComb.coe_circleToQuat
/-- info: 'TopComb.coe_circleToQuat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_circleToQuat

#check TopComb.continuous_circleToQuat
/-- info: 'TopComb.continuous_circleToQuat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_circleToQuat

#check TopComb.circleToQuat_injective
/-- info: 'TopComb.circleToQuat_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleToQuat_injective

#check TopComb.continuous_quatDiagonal
/-- info: 'TopComb.continuous_quatDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_quatDiagonal

#check TopComb.quatDiagonal_mem_quatVecStab_iff
/-- info: 'TopComb.quatDiagonal_mem_quatVecStab_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatDiagonal_mem_quatVecStab_iff

#check TopComb.continuous_quatTorusHom
/-- info: 'TopComb.continuous_quatTorusHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_quatTorusHom

#check TopComb.quatTorusHom_mem_iff
/-- info: 'TopComb.quatTorusHom_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatTorusHom_mem_iff

#check TopComb.quatTorus_le_stabOne
/-- info: 'TopComb.quatTorus_le_stabOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatTorus_le_stabOne

#check TopComb.eq_single_of_quatTorus_le
/-- info: 'TopComb.eq_single_of_quatTorus_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_single_of_quatTorus_le

#check TopComb.quatUnitary_mulVec_ne_zero
/-- info: 'TopComb.quatUnitary_mulVec_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatUnitary_mulVec_ne_zero

#check TopComb.eq_quatStabOne_of_torus_le
/-- info: 'TopComb.eq_quatStabOne_of_torus_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_quatStabOne_of_torus_le

#check TopComb.not_quatTorus_le_stabTwo
/-- info: 'TopComb.not_quatTorus_le_stabTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_quatTorus_le_stabTwo

#check TopComb.mem_fixedPoints_quatTorus_iff
/-- info: 'TopComb.mem_fixedPoints_quatTorus_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedPoints_quatTorus_iff

#check TopComb.finite_range_comap_stabilizer_quat
/-- info: 'TopComb.finite_range_comap_stabilizer_quat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_range_comap_stabilizer_quat

#check TopComb.quatU_smul_mem_fixedPoints
/-- info: 'TopComb.quatU_smul_mem_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatU_smul_mem_fixedPoints

#check TopComb.quatU_smul_injective
/-- info: 'TopComb.quatU_smul_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatU_smul_injective

#check TopComb.injective_sectionQuatTorus
/-- info: 'TopComb.injective_sectionQuatTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_sectionQuatTorus

#check TopComb.mem_range_sectionQuatTorus
/-- info: 'TopComb.mem_range_sectionQuatTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_sectionQuatTorus

/-! ### `QuaternionicTorusBundle` -/

#check TopComb.isFiniteDimRealLieGroup_quatSphere
/-- info: 'TopComb.isFiniteDimRealLieGroup_quatSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteDimRealLieGroup_quatSphere

#check TopComb.commute_quatU_torus
/-- info: 'TopComb.commute_quatU_torus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.commute_quatU_torus

#check TopComb.coe_quat_smul
/-- info: 'TopComb.coe_quat_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_quat_smul

#check TopComb.fixedPoints_quat_isotropy
/-- info: 'TopComb.fixedPoints_quat_isotropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_quat_isotropy

#check TopComb.quat_smul_eq_self
/-- info: 'TopComb.quat_smul_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quat_smul_eq_self

#check TopComb.coe_quatTorusProj
/-- info: 'TopComb.coe_quatTorusProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_quatTorusProj

#check TopComb.quatTorusProj_eq_iff
/-- info: 'TopComb.quatTorusProj_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatTorusProj_eq_iff

#check TopComb.quatTorusProj_surjective
/-- info: 'TopComb.quatTorusProj_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatTorusProj_surjective

#check TopComb.compactSpace_of_spaceOver_diskFive
/-- info: 'TopComb.compactSpace_of_spaceOver_diskFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_of_spaceOver_diskFive

#check TopComb.isClosed_fixedPoints_quatTorus
/-- info: 'TopComb.isClosed_fixedPoints_quatTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_fixedPoints_quatTorus

#check TopComb.compactSpace_fixedPoints_quatTorus
/-- info: 'TopComb.compactSpace_fixedPoints_quatTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_fixedPoints_quatTorus

#check TopComb.hasEquivariantCharts_quatTorusProj
/-- info: 'TopComb.hasEquivariantCharts_quatTorusProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEquivariantCharts_quatTorusProj

#check TopComb.isLocallyEuclideanAt_quatSphere
/-- info: 'TopComb.isLocallyEuclideanAt_quatSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclideanAt_quatSphere

#check TopComb.isLocallyEuclideanAt_sphereFour
/-- info: 'TopComb.isLocallyEuclideanAt_sphereFour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclideanAt_sphereFour

#check TopComb.isLocallyEuclideanAt_fixedPoints_quatTorus
/-- info: 'TopComb.isLocallyEuclideanAt_fixedPoints_quatTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclideanAt_fixedPoints_quatTorus

#check TopComb.isLocallyEuclidean_fixedPoints_quatTorus
/-- info: 'TopComb.isLocallyEuclidean_fixedPoints_quatTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclidean_fixedPoints_quatTorus

#check TopComb.natAbs_quatClass_eq_one_of_fixedPoints
/-- info: 'TopComb.natAbs_quatClass_eq_one_of_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natAbs_quatClass_eq_one_of_fixedPoints

#check TopComb.nonempty_fixedPoints_quatPairSphere_homeomorph
/-- info: 'TopComb.nonempty_fixedPoints_quatPairSphere_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_fixedPoints_quatPairSphere_homeomorph

#check TopComb.isIntCohomologySphere_sphereSeven
/-- info: 'TopComb.isIntCohomologySphere_sphereSeven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIntCohomologySphere_sphereSeven

#check TopComb.nonempty_equivariantHomeomorph_of_natAbs_quatClass
/-- info: 'TopComb.nonempty_equivariantHomeomorph_of_natAbs_quatClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equivariantHomeomorph_of_natAbs_quatClass

#check TopComb.fixedPoints_quatTorus_sphere_tfae
/-- info: 'TopComb.fixedPoints_quatTorus_sphere_tfae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_quatTorus_sphere_tfae

#check TopComb.natAbs_quatClass_eq_one
/-- info: 'TopComb.natAbs_quatClass_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natAbs_quatClass_eq_one

#check TopComb.isIntCohomologySphere_quatPairSphere
/-- info: 'TopComb.isIntCohomologySphere_quatPairSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIntCohomologySphere_quatPairSphere

#check TopComb.quatOverDisk_isIntCohomologySphere_iff
/-- info: 'TopComb.quatOverDisk_isIntCohomologySphere_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatOverDisk_isIntCohomologySphere_iff

#check TopComb.quatOverDisk_equivalent_or_reflect
/-- info: 'TopComb.quatOverDisk_equivalent_or_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quatOverDisk_equivalent_or_reflect

#check TopComb.nonempty_equivariantHomeomorph_quatPairSphere
/-- info: 'TopComb.nonempty_equivariantHomeomorph_quatPairSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equivariantHomeomorph_quatPairSphere

/-! ### `HomogeneousPairs` -/

#check TopComb.nonempty_normalizerQuotient_equiv
/-- info: 'TopComb.nonempty_normalizerQuotient_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_normalizerQuotient_equiv

#check TopComb.mem_orbit_coset_one
/-- info: 'TopComb.mem_orbit_coset_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_orbit_coset_one

#check TopComb.nonempty_normalizerQuotient_unitary
/-- info: 'TopComb.nonempty_normalizerQuotient_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_normalizerQuotient_unitary

#check TopComb.nonempty_normalizerQuotient_quaternionic
/-- info: 'TopComb.nonempty_normalizerQuotient_quaternionic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_normalizerQuotient_quaternionic

#check TopComb.areEquivalentMaps_unitary
/-- info: 'TopComb.areEquivalentMaps_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.areEquivalentMaps_unitary

#check TopComb.areEquivalentMaps_quaternionic
/-- info: 'TopComb.areEquivalentMaps_quaternionic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.areEquivalentMaps_quaternionic
