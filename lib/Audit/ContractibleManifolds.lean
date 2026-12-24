module

import TopComb.TransformationGroups.ContractibleManifolds.CircleActions
import TopComb.TransformationGroups.ContractibleManifolds.Disk
import TopComb.TransformationGroups.ContractibleManifolds.Double
import TopComb.TransformationGroups.ContractibleManifolds.Embedding
import TopComb.TransformationGroups.ContractibleManifolds.OrthogonalActions

/-! # Axiom audit of the library: compact contractible manifolds bounded by a sphere

Prints the statements of `TopComb/TransformationGroups/ContractibleManifolds/` on compact
contractible manifolds with boundary, on their doubles, and on orthogonal actions with fixed point
set of complementary dimension (Bredon, *Introduction to Compact Transformation Groups*,
Corollaries V.2.2 and V.2.3), and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ContractibleManifolds.lean`. -/

#check TopComb.IsManifoldWithBoundaryOfDim.exists_collarFunction
/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.exists_collarFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.exists_collarFunction

#check TopComb.signRep
/-- info: 'TopComb.signRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signRep

#check TopComb.exists_orthogonalOp_signRep_eq
/-- info: 'TopComb.exists_orthogonalOp_signRep_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthogonalOp_signRep_eq

#check TopComb.DoubleModel
/-- info: 'TopComb.DoubleModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleModel

#check TopComb.DoubleModel.height
/-- info: 'TopComb.DoubleModel.height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleModel.height

#check TopComb.DoubleModel.abs_height
/-- info: 'TopComb.DoubleModel.abs_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleModel.abs_height

#check TopComb.DoubleModel.ext_height
/-- info: 'TopComb.DoubleModel.ext_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleModel.ext_height

#check TopComb.DoubleModel.ofHeight
/-- info: 'TopComb.DoubleModel.ofHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleModel.ofHeight

#check TopComb.DoubleModel.height_ofHeight
/-- info: 'TopComb.DoubleModel.height_ofHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleModel.height_ofHeight

#check TopComb.DoubleModel.base_ofHeight
/-- info: 'TopComb.DoubleModel.base_ofHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleModel.base_ofHeight

#check TopComb.DoubleModel.continuous_height
/-- info: 'TopComb.DoubleModel.continuous_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleModel.continuous_height

#check TopComb.DoubleModel.continuous_ofHeight
/-- info: 'TopComb.DoubleModel.continuous_ofHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleModel.continuous_ofHeight

#check TopComb.DoubleModel.upperHomeomorph
/-- info: 'TopComb.DoubleModel.upperHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleModel.upperHomeomorph

#check TopComb.DoubleModel.isLocallyEuclidean
/-- info: 'TopComb.DoubleModel.isLocallyEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleModel.isLocallyEuclidean

#check TopComb.DoubleModel.isIntCohomologySphere
/-- info: 'TopComb.DoubleModel.isIntCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleModel.isIntCohomologySphere

#check TopComb.DoubleModel.simplyConnectedSpace
/-- info: 'TopComb.DoubleModel.simplyConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleModel.simplyConnectedSpace

#check TopComb.IsManifoldWithBoundaryOfDim.isIntCohomologySphere_manifoldBoundary
/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.isIntCohomologySphere_manifoldBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.isIntCohomologySphere_manifoldBoundary

#check TopComb.pathConnectedSpace_euclideanSphere
/-- info: 'TopComb.pathConnectedSpace_euclideanSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pathConnectedSpace_euclideanSphere

#check TopComb.IsManifoldWithBoundaryOfDim.nonempty_homeomorph_closedBall_one
/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.nonempty_homeomorph_closedBall_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.nonempty_homeomorph_closedBall_one

#check TopComb.IsManifoldWithBoundaryOfDim.nonempty_homeomorph_closedBall_two
/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.nonempty_homeomorph_closedBall_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.nonempty_homeomorph_closedBall_two

#check TopComb.IsManifoldWithBoundaryOfDim.exists_height_collar
/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.exists_height_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.exists_height_collar

#check TopComb.IsManifoldWithBoundaryOfDim.nonempty_homeomorph_closedBall_of_five_le
/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.nonempty_homeomorph_closedBall_of_five_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.nonempty_homeomorph_closedBall_of_five_le

#check TopComb.IsManifoldWithBoundaryOfDim.nonempty_homeomorph_closedBall
/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.nonempty_homeomorph_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.nonempty_homeomorph_closedBall

#check TopComb.IsManifoldWithBoundaryOfDim.nonempty_homeomorph_sphere_iff
/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.nonempty_homeomorph_sphere_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.nonempty_homeomorph_sphere_iff

#check TopComb.IsOrthogonalAction
/-- info: 'TopComb.IsOrthogonalAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrthogonalAction

#check TopComb.exists_orthogonalOp_of_norm_map
/-- info: 'TopComb.exists_orthogonalOp_of_norm_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthogonalOp_of_norm_map

#check TopComb.IsOrthogonalAction.of_representation
/-- info: 'TopComb.IsOrthogonalAction.of_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrthogonalAction.of_representation

#check TopComb.orthogonalAddTrivial
/-- info: 'TopComb.orthogonalAddTrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalAddTrivial

#check TopComb.orthogonalAddTrivial_apply
/-- info: 'TopComb.orthogonalAddTrivial_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalAddTrivial_apply

#check TopComb.norm_orthogonalAddTrivial
/-- info: 'TopComb.norm_orthogonalAddTrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_orthogonalAddTrivial

#check TopComb.continuous_orthogonalAddTrivial
/-- info: 'TopComb.continuous_orthogonalAddTrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orthogonalAddTrivial

#check TopComb.IsOrthogonalAction.isOrthogonalSphere
/-- info: 'TopComb.IsOrthogonalAction.isOrthogonalSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrthogonalAction.isOrthogonalSphere

#check TopComb.IsOrthogonalAction.fixedPoints_homeomorph_sphere
/-- info: 'TopComb.IsOrthogonalAction.fixedPoints_homeomorph_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrthogonalAction.fixedPoints_homeomorph_sphere

#check TopComb.ballModelHeight
/-- info: 'TopComb.ballModelHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballModelHeight

#check TopComb.ballModelHeight_nonneg
/-- info: 'TopComb.ballModelHeight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballModelHeight_nonneg

#check TopComb.ballModelHeight_sq
/-- info: 'TopComb.ballModelHeight_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballModelHeight_sq

#check TopComb.continuous_ballModelHeight
/-- info: 'TopComb.continuous_ballModelHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_ballModelHeight

#check TopComb.isManifoldWithBoundaryOfDim_closedBall
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_closedBall

#check TopComb.ballModelHeight_eq_zero_iff
/-- info: 'TopComb.ballModelHeight_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballModelHeight_eq_zero_iff

#check TopComb.norm_toLp_ballModel
/-- info: 'TopComb.norm_toLp_ballModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_toLp_ballModel

#check TopComb.norm_snd_le_one
/-- info: 'TopComb.norm_snd_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_snd_le_one

#check TopComb.norm_fst_eq_ballModelHeight
/-- info: 'TopComb.norm_fst_eq_ballModelHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_fst_eq_ballModelHeight

#check TopComb.ballModelHomeomorph
/-- info: 'TopComb.ballModelHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballModelHomeomorph

#check TopComb.isOrthogonalAction_of_isolated_fixedPoint
/-- info: 'TopComb.isOrthogonalAction_of_isolated_fixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrthogonalAction_of_isolated_fixedPoint

#check TopComb.IsComplementaryAction.exists_homeomorph_unitSphere
/-- info: 'TopComb.IsComplementaryAction.exists_homeomorph_unitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction.exists_homeomorph_unitSphere

#check TopComb.IsComplementaryAction.isOrthogonalAction_of_homeomorph
/-- info: 'TopComb.IsComplementaryAction.isOrthogonalAction_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction.isOrthogonalAction_of_homeomorph

#check TopComb.IsComplementaryAction.nonempty_fixedPoints_homeomorph
/-- info: 'TopComb.IsComplementaryAction.nonempty_fixedPoints_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction.nonempty_fixedPoints_homeomorph

#check TopComb.IsComplementaryAction.nonempty_quotient_homeomorph_closedBall
/-- info: 'TopComb.IsComplementaryAction.nonempty_quotient_homeomorph_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction.nonempty_quotient_homeomorph_closedBall

#check TopComb.IsComplementaryAction.isOrthogonalAction_iff
/-- info: 'TopComb.IsComplementaryAction.isOrthogonalAction_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction.isOrthogonalAction_iff

#check TopComb.IsComplementaryAction.nonempty_fixedPoints_homeomorph_sphere_iff
/-- info: 'TopComb.IsComplementaryAction.nonempty_fixedPoints_homeomorph_sphere_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction.nonempty_fixedPoints_homeomorph_sphere_iff

#check TopComb.SumCoordinates
/-- info: 'TopComb.SumCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumCoordinates

#check TopComb.nonempty_sumCoordinates
/-- info: 'TopComb.nonempty_sumCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_sumCoordinates

#check TopComb.JoinModel
/-- info: 'TopComb.JoinModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel

#check TopComb.JoinModel.dir
/-- info: 'TopComb.JoinModel.dir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.dir

#check TopComb.JoinModel.alt
/-- info: 'TopComb.JoinModel.alt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.alt

#check TopComb.JoinModel.coord_dir_alt
/-- info: 'TopComb.JoinModel.coord_dir_alt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.coord_dir_alt

#check TopComb.JoinModel.ext_dir_alt
/-- info: 'TopComb.JoinModel.ext_dir_alt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.ext_dir_alt

#check TopComb.JoinModel.symm_coord_smul
/-- info: 'TopComb.JoinModel.symm_coord_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.symm_coord_smul

#check TopComb.JoinModel.dir_smul
/-- info: 'TopComb.JoinModel.dir_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.dir_smul

#check TopComb.JoinModel.alt_smul
/-- info: 'TopComb.JoinModel.alt_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.alt_smul

#check TopComb.JoinModel.norm_dir_alt
/-- info: 'TopComb.JoinModel.norm_dir_alt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.norm_dir_alt

#check TopComb.JoinModel.ofDirAlt
/-- info: 'TopComb.JoinModel.ofDirAlt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.ofDirAlt

#check TopComb.JoinModel.dir_ofDirAlt
/-- info: 'TopComb.JoinModel.dir_ofDirAlt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.dir_ofDirAlt

#check TopComb.JoinModel.alt_ofDirAlt
/-- info: 'TopComb.JoinModel.alt_ofDirAlt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.alt_ofDirAlt

#check TopComb.JoinModel.base_ofDirAlt
/-- info: 'TopComb.JoinModel.base_ofDirAlt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.base_ofDirAlt

#check TopComb.JoinModel.continuous_dir
/-- info: 'TopComb.JoinModel.continuous_dir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.continuous_dir

#check TopComb.JoinModel.continuous_alt
/-- info: 'TopComb.JoinModel.continuous_alt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.continuous_alt

#check TopComb.JoinModel.continuous_ofDirAlt
/-- info: 'TopComb.JoinModel.continuous_ofDirAlt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.continuous_ofDirAlt

#check TopComb.JoinModel.exists_isEmbedding
/-- info: 'TopComb.JoinModel.exists_isEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.exists_isEmbedding

#check TopComb.JoinModel.mem_fixedPoints_iff
/-- info: 'TopComb.JoinModel.mem_fixedPoints_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.mem_fixedPoints_iff

#check TopComb.JoinModel.fixedPointsHomeomorph
/-- info: 'TopComb.JoinModel.fixedPointsHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.fixedPointsHomeomorph

#check TopComb.JoinModel.exists_orbit_homeomorph
/-- info: 'TopComb.JoinModel.exists_orbit_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.exists_orbit_homeomorph

#check TopComb.JoinModel.isComplementaryAction
/-- info: 'TopComb.JoinModel.isComplementaryAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinModel.isComplementaryAction

#check TopComb.IsComplementaryAction.exists_isEmbedding
/-- info: 'TopComb.IsComplementaryAction.exists_isEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsComplementaryAction.exists_isEmbedding

#check TopComb.exists_circle_rotation
/-- info: 'TopComb.exists_circle_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_circle_rotation

#check TopComb.exists_pow_rotation
/-- info: 'TopComb.exists_pow_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pow_rotation

#check TopComb.exists_isometry_planar
/-- info: 'TopComb.exists_isometry_planar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isometry_planar

#check TopComb.exists_circle_rotation_homeomorph_of_unitSphere
/-- info: 'TopComb.exists_circle_rotation_homeomorph_of_unitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_circle_rotation_homeomorph_of_unitSphere

#check TopComb.coveringDim_circle_quotient
/-- info: 'TopComb.coveringDim_circle_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_circle_quotient

#check TopComb.exists_circle_rotation_homeomorph
/-- info: 'TopComb.exists_circle_rotation_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_circle_rotation_homeomorph
