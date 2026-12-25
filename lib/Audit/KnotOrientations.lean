module

import TopComb.TransformationGroups.KnotOrientations.BaseTubeSigns
import TopComb.TransformationGroups.KnotOrientations.EquivariantIsotopies
import TopComb.TransformationGroups.KnotOrientations.Frames
import TopComb.TransformationGroups.KnotOrientations.Orientable
import TopComb.TransformationGroups.KnotOrientations.Orientations
import TopComb.TransformationGroups.KnotOrientations.OrientedCorrespondence
import TopComb.TransformationGroups.KnotOrientations.OrientedPairs
import TopComb.TransformationGroups.KnotOrientations.OrientedUniqueness
import TopComb.TransformationGroups.KnotOrientations.Triples
import TopComb.TransformationGroups.KnotOrientations.TubeFrames
import TopComb.TransformationGroups.KnotOrientations.TubePoints

/-!
# Axiom audit of the library: orientations of `O(n)`-knot manifolds

The public definitions and results of `TopComb/TransformationGroups/KnotOrientations/`: the
orientations of `O(n)`-knot manifolds (G. E. Bredon, *Introduction to Compact Transformation
Groups*, p. 337). Run with `lake env lean -DwarningAsError=true Audit/KnotOrientations.lean`; the
guards require that nothing depends on axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

#check TopComb.PreservesOrientation
/-- info: 'TopComb.PreservesOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PreservesOrientation

#check TopComb.preservesOrientation_of_positive_iff
/-- info: 'TopComb.preservesOrientation_of_positive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.preservesOrientation_of_positive_iff

#check TopComb.PreservesOrientation.comp
/-- info: 'TopComb.PreservesOrientation.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PreservesOrientation.comp

#check TopComb.baseZeroFrame
/-- info: 'TopComb.baseZeroFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseZeroFrame

#check TopComb.IsBaseTube.baseZeroFrame_eq
/-- info: 'TopComb.IsBaseTube.baseZeroFrame_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBaseTube.baseZeroFrame_eq

#check TopComb.IsKnotTube.sameSide_baseFrame_iff
/-- info: 'TopComb.IsKnotTube.sameSide_baseFrame_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotTube.sameSide_baseFrame_iff

#check TopComb.fibreRotation
/-- info: 'TopComb.fibreRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fibreRotation

#check TopComb.fibreRotation_apply
/-- info: 'TopComb.fibreRotation_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fibreRotation_apply

#check TopComb.norm_conjCoeff_fibreRotation_lt
/-- info: 'TopComb.norm_conjCoeff_fibreRotation_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_conjCoeff_fibreRotation_lt

#check TopComb.KnotTubePoint.map
/-- info: 'TopComb.KnotTubePoint.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.map

#check TopComb.KnotTubePoint.mfderiv_tube_map
/-- info: 'TopComb.KnotTubePoint.mfderiv_tube_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.mfderiv_tube_map

#check TopComb.KnotTubePoint.totalFrame_map
/-- info: 'TopComb.KnotTubePoint.totalFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.totalFrame_map

#check TopComb.KnotTubePoint.fixedFrame_map
/-- info: 'TopComb.KnotTubePoint.fixedFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.fixedFrame_map

#check TopComb.KnotTubePoint.baseFrame_comp
/-- info: 'TopComb.KnotTubePoint.baseFrame_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.baseFrame_comp

#check TopComb.KnotTubePoint.orbitFrame_map
/-- info: 'TopComb.KnotTubePoint.orbitFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.orbitFrame_map

#check TopComb.TubeIsotopic.exists_diffeotopy
/-- info: 'TopComb.TubeIsotopic.exists_diffeotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeIsotopic.exists_diffeotopy

#check TopComb.IsKnotManifold.exists_diffeotopy_tube
/-- info: 'TopComb.IsKnotManifold.exists_diffeotopy_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotManifold.exists_diffeotopy_tube

#check TopComb.sameSide_append_iff
/-- info: 'TopComb.sameSide_append_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSide_append_iff

#check TopComb.joinFrame
/-- info: 'TopComb.joinFrame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinFrame

#check TopComb.linearIndependent_joinFrame
/-- info: 'TopComb.linearIndependent_joinFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearIndependent_joinFrame

#check TopComb.map_joinFrame
/-- info: 'TopComb.map_joinFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_joinFrame

#check TopComb.sameSide_map_joinFrame_iff
/-- info: 'TopComb.sameSide_map_joinFrame_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSide_map_joinFrame_iff

#check TopComb.sameSide_joinFrame_iff
/-- info: 'TopComb.sameSide_joinFrame_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSide_joinFrame_iff

#check TopComb.zero_lt_mul_iff_iff
/-- info: 'TopComb.zero_lt_mul_iff_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zero_lt_mul_iff_iff

#check TopComb.complexVec
/-- info: 'TopComb.complexVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexVec

#check TopComb.complexIndex
/-- info: 'TopComb.complexIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexIndex

#check TopComb.complexFrame
/-- info: 'TopComb.complexFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexFrame

#check TopComb.linearIndependent_complexFrame
/-- info: 'TopComb.linearIndependent_complexFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearIndependent_complexFrame

#check TopComb.turnMatrix
/-- info: 'TopComb.turnMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.turnMatrix

#check TopComb.det_turnMatrix
/-- info: 'TopComb.det_turnMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_turnMatrix

#check TopComb.frameRight_complexVec
/-- info: 'TopComb.frameRight_complexVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameRight_complexVec

#check TopComb.exists_matrix_frameRight
/-- info: 'TopComb.exists_matrix_frameRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_matrix_frameRight

#check TopComb.exists_matrix_map
/-- info: 'TopComb.exists_matrix_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_matrix_map

#check TopComb.sameSide_joinFrame_complex_iff
/-- info: 'TopComb.sameSide_joinFrame_complex_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSide_joinFrame_complex_iff

#check TopComb.baseVec
/-- info: 'TopComb.baseVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseVec

#check TopComb.linearIndependent_baseVec
/-- info: 'TopComb.linearIndependent_baseVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearIndependent_baseVec

#check TopComb.sameSide_joinFrame_base_iff
/-- info: 'TopComb.sameSide_joinFrame_base_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSide_joinFrame_base_iff

#check TopComb.isFixedFrame_id_iff
/-- info: 'TopComb.isFixedFrame_id_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFixedFrame_id_iff

#check TopComb.sameSide_iff_iff
/-- info: 'TopComb.sameSide_iff_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSide_iff_iff

#check TopComb.nonempty_orientation_of_trivialDoubleCovers
/-- info: 'TopComb.nonempty_orientation_of_trivialDoubleCovers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_orientation_of_trivialDoubleCovers

#check TopComb.nonempty_orientation_of_contractible
/-- info: 'TopComb.nonempty_orientation_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_orientation_of_contractible

#check TopComb.isPreconnected_boundary
/-- info: 'TopComb.isPreconnected_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_boundary

#check TopComb.IsKnotOrbitMap.simplyConnectedSpace
/-- info: 'TopComb.IsKnotOrbitMap.simplyConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.simplyConnectedSpace

#check TopComb.IsKnotOrbitMap.nonempty_orientation
/-- info: 'TopComb.IsKnotOrbitMap.nonempty_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.nonempty_orientation

#check TopComb.TotalOrientation
/-- info: 'TopComb.TotalOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TotalOrientation

#check TopComb.FixedSetOrientation
/-- info: 'TopComb.FixedSetOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetOrientation

#check TopComb.OrbitOrientation
/-- info: 'TopComb.OrbitOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitOrientation

#check TopComb.IsKnotOrbitMap.exists_tube_eq
/-- info: 'TopComb.IsKnotOrbitMap.exists_tube_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.exists_tube_eq

#check TopComb.IsKnotOrbitMap.nonempty_tubePoint
/-- info: 'TopComb.IsKnotOrbitMap.nonempty_tubePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.nonempty_tubePoint

#check TopComb.IsKnotOrbitMap.iff_of_locally
/-- info: 'TopComb.IsKnotOrbitMap.iff_of_locally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.iff_of_locally

#check TopComb.IsKnotOrbitMap.existsUnique_orientation
/-- info: 'TopComb.IsKnotOrbitMap.existsUnique_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.existsUnique_orientation

#check TopComb.IsKnotOrbitMap.existsUnique_orientation_of_even
/-- info: 'TopComb.IsKnotOrbitMap.existsUnique_orientation_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.existsUnique_orientation_of_even

#check TopComb.IsKnotOrbitMap.existsUnique_orientation_of_odd
/-- info: 'TopComb.IsKnotOrbitMap.existsUnique_orientation_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.existsUnique_orientation_of_odd

#check TopComb.KnotTubePoint.submanifoldFrame
/-- info: 'TopComb.KnotTubePoint.submanifoldFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.submanifoldFrame

#check TopComb.PreservesOrbitOrientation
/-- info: 'TopComb.PreservesOrbitOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PreservesOrbitOrientation

#check TopComb.KnotOrientation.IsEquivalent
/-- info: 'TopComb.KnotOrientation.IsEquivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotOrientation.IsEquivalent

#check TopComb.KnotOrientation.IsPairEquivalent
/-- info: 'TopComb.KnotOrientation.IsPairEquivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotOrientation.IsPairEquivalent

#check TopComb.IsKnotOrbitMap.exists_fixedFrame_eq
/-- info: 'TopComb.IsKnotOrbitMap.exists_fixedFrame_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.exists_fixedFrame_eq

#check TopComb.KnotOrientation.isEquivalent_of_covers
/-- info: 'TopComb.KnotOrientation.isEquivalent_of_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotOrientation.isEquivalent_of_covers

#check TopComb.KnotOrientation.IsPairEquivalent.isEquivalent
/-- info: 'TopComb.KnotOrientation.IsPairEquivalent.isEquivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotOrientation.IsPairEquivalent.isEquivalent

#check TopComb.linearIndependent_of_apply_eq
/-- info: 'TopComb.linearIndependent_of_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearIndependent_of_apply_eq

#check TopComb.IsKnotOrbitMap.contMDiffAt_of_notMem
/-- info: 'TopComb.IsKnotOrbitMap.contMDiffAt_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.contMDiffAt_of_notMem

#check TopComb.IsKnotOrbitMap.contMDiff
/-- info: 'TopComb.IsKnotOrbitMap.contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.contMDiff

#check TopComb.IsKnotOrbitMap.exists_linearIndependent
/-- info: 'TopComb.IsKnotOrbitMap.exists_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.exists_linearIndependent

#check TopComb.IsKnotOrbitMap.exists_diffeotopy_pair
/-- info: 'TopComb.IsKnotOrbitMap.exists_diffeotopy_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.exists_diffeotopy_pair

#check TopComb.IsKnotOrbitMap.preservesOrientation_of_diffeotopy
/-- info: 'TopComb.IsKnotOrbitMap.preservesOrientation_of_diffeotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.preservesOrientation_of_diffeotopy

#check TopComb.zeroFrame_eq
/-- info: 'TopComb.zeroFrame_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroFrame_eq

#check TopComb.KnotTubePoint.fixedFrame_eq
/-- info: 'TopComb.KnotTubePoint.fixedFrame_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.fixedFrame_eq

#check TopComb.KnotOrientation.IsEquivalent.isPairEquivalent
/-- info: 'TopComb.KnotOrientation.IsEquivalent.isPairEquivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotOrientation.IsEquivalent.isPairEquivalent

#check TopComb.KnotOrientation.isEquivalent_iff
/-- info: 'TopComb.KnotOrientation.isEquivalent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotOrientation.isEquivalent_iff

#check TopComb.iff_of_iff_iff_iff
/-- info: 'TopComb.iff_of_iff_iff_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iff_of_iff_iff_iff

#check TopComb.IsKnotOrbitMap.preservesOrientation_of_rotation
/-- info: 'TopComb.IsKnotOrbitMap.preservesOrientation_of_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.preservesOrientation_of_rotation

#check TopComb.IsKnotOrbitMap.exists_diffeomorph_over
/-- info: 'TopComb.IsKnotOrbitMap.exists_diffeomorph_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.exists_diffeomorph_over

#check TopComb.IsKnotOrbitMap.exists_diffeomorph_preserving_of_lt
/-- info: 'TopComb.IsKnotOrbitMap.exists_diffeomorph_preserving_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.exists_diffeomorph_preserving_of_lt

#check TopComb.IsKnotOrbitMap.exists_diffeomorph_preserving
/-- info: 'TopComb.IsKnotOrbitMap.exists_diffeomorph_preserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.exists_diffeomorph_preserving

#check TopComb.FixedOrientation.card_eq_two
/-- info: 'TopComb.FixedOrientation.card_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.card_eq_two

#check TopComb.KnotTubePoint.positive_iff_iff_sameSide
/-- info: 'TopComb.KnotTubePoint.positive_iff_iff_sameSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.positive_iff_iff_sameSide

#check TopComb.IsKnotOrbitMap.neg_smul_eq_iff
/-- info: 'TopComb.IsKnotOrbitMap.neg_smul_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.neg_smul_eq_iff

#check TopComb.IsKnotOrbitMap.nonempty_fixedSetOrientation
/-- info: 'TopComb.IsKnotOrbitMap.nonempty_fixedSetOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.nonempty_fixedSetOrientation

#check TopComb.KnotOrientation
/-- info: 'TopComb.KnotOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotOrientation

#check TopComb.IsKnotOrbitMap.bijective_orbit_fixedSet
/-- info: 'TopComb.IsKnotOrbitMap.bijective_orbit_fixedSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.bijective_orbit_fixedSet

#check TopComb.IsKnotOrbitMap.card_knotOrientation
/-- info: 'TopComb.IsKnotOrbitMap.card_knotOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.card_knotOrientation

#check TopComb.mfderivWithin_apply_of_eventually
/-- info: 'TopComb.mfderivWithin_apply_of_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderivWithin_apply_of_eventually

#check TopComb.mfderiv_apply_of_eventually
/-- info: 'TopComb.mfderiv_apply_of_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_apply_of_eventually

#check TopComb.hasDerivWithinAt_fst_curve
/-- info: 'TopComb.hasDerivWithinAt_fst_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasDerivWithinAt_fst_curve

#check TopComb.tubeFrame
/-- info: 'TopComb.tubeFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tubeFrame

#check TopComb.zeroFrame
/-- info: 'TopComb.zeroFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroFrame

#check TopComb.baseFrame
/-- info: 'TopComb.baseFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseFrame

#check TopComb.uniqueMDiffOn_base
/-- info: 'TopComb.uniqueMDiffOn_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.uniqueMDiffOn_base

#check TopComb.uniqueMDiffWithinAt_base
/-- info: 'TopComb.uniqueMDiffWithinAt_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.uniqueMDiffWithinAt_base

#check TopComb.gramTheta_real_smul
/-- info: 'TopComb.gramTheta_real_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramTheta_real_smul

#check TopComb.fderiv_gramTheta_zero
/-- info: 'TopComb.fderiv_gramTheta_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fderiv_gramTheta_zero

#check TopComb.gramTheta_snd_frameRight
/-- info: 'TopComb.gramTheta_snd_frameRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramTheta_snd_frameRight

#check TopComb.eq_of_gramTheta_curve
/-- info: 'TopComb.eq_of_gramTheta_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_gramTheta_curve

#check TopComb.IsKnotTube.exists_change
/-- info: 'TopComb.IsKnotTube.exists_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotTube.exists_change

#check TopComb.mdifferentiableAt_gramTheta_prod
/-- info: 'TopComb.mdifferentiableAt_gramTheta_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mdifferentiableAt_gramTheta_prod

#check TopComb.mdifferentiableAt_smul_prod
/-- info: 'TopComb.mdifferentiableAt_smul_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mdifferentiableAt_smul_prod

#check TopComb.mfderiv_gramTheta_prod
/-- info: 'TopComb.mfderiv_gramTheta_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_gramTheta_prod

#check TopComb.mfderiv_smul_prod
/-- info: 'TopComb.mfderiv_smul_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_smul_prod

#check TopComb.IsKnotTube.exists_derivatives
/-- info: 'TopComb.IsKnotTube.exists_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotTube.exists_derivatives

#check TopComb.IsKnotTube.injective_mfderiv
/-- info: 'TopComb.IsKnotTube.injective_mfderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotTube.injective_mfderiv

#check TopComb.IsKnotTube.injective_mfderivWithin
/-- info: 'TopComb.IsKnotTube.injective_mfderivWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotTube.injective_mfderivWithin

#check TopComb.IsKnotTube.exists_sign
/-- info: 'TopComb.IsKnotTube.exists_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotTube.exists_sign

#check TopComb.FixedOrientation.positive_iff_positive_iff
/-- info: 'TopComb.FixedOrientation.positive_iff_positive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.positive_iff_positive_iff

#check TopComb.exists_frame_continuousAt
/-- info: 'TopComb.exists_frame_continuousAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_frame_continuousAt

#check TopComb.continuousAt_tangent_slice
/-- info: 'TopComb.continuousAt_tangent_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousAt_tangent_slice

#check TopComb.continuousAt_joinFrame
/-- info: 'TopComb.continuousAt_joinFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousAt_joinFrame

#check TopComb.framePair_eq_zero_of_neg
/-- info: 'TopComb.framePair_eq_zero_of_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.framePair_eq_zero_of_neg

#check TopComb.KnotTubePoint
/-- info: 'TopComb.KnotTubePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint

#check TopComb.KnotTubePoint.point
/-- info: 'TopComb.KnotTubePoint.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.point

#check TopComb.KnotTubePoint.basePoint
/-- info: 'TopComb.KnotTubePoint.basePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.basePoint

#check TopComb.KnotTubePoint.totalFrame
/-- info: 'TopComb.KnotTubePoint.totalFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.totalFrame

#check TopComb.KnotTubePoint.fixedFrame
/-- info: 'TopComb.KnotTubePoint.fixedFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.fixedFrame

#check TopComb.KnotTubePoint.orbitFrame
/-- info: 'TopComb.KnotTubePoint.orbitFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.orbitFrame

#check TopComb.KnotTubePoint.move
/-- info: 'TopComb.KnotTubePoint.move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.move

#check TopComb.KnotTubePoint.isFixedFrame_totalFrame
/-- info: 'TopComb.KnotTubePoint.isFixedFrame_totalFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.isFixedFrame_totalFrame

#check TopComb.KnotTubePoint.isFixedFrame_orbitFrame
/-- info: 'TopComb.KnotTubePoint.isFixedFrame_orbitFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.isFixedFrame_orbitFrame

#check TopComb.KnotTubePoint.mdifferentiableAt_neg
/-- info: 'TopComb.KnotTubePoint.mdifferentiableAt_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.mdifferentiableAt_neg

#check TopComb.isFixedFrame_slice
/-- info: 'TopComb.isFixedFrame_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFixedFrame_slice

#check TopComb.KnotTubePoint.isFixedFrame_fixedFrame
/-- info: 'TopComb.KnotTubePoint.isFixedFrame_fixedFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.isFixedFrame_fixedFrame

#check TopComb.KnotTubePoint.neg_smul_point
/-- info: 'TopComb.KnotTubePoint.neg_smul_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.neg_smul_point

#check TopComb.KnotTubePoint.map_point
/-- info: 'TopComb.KnotTubePoint.map_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.map_point

#check TopComb.KnotTubePoint.basePoint_eq
/-- info: 'TopComb.KnotTubePoint.basePoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.basePoint_eq

#check TopComb.KnotTubePoint.continuousAt_totalFrame
/-- info: 'TopComb.KnotTubePoint.continuousAt_totalFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.continuousAt_totalFrame

#check TopComb.KnotTubePoint.continuousAt_fixedFrame
/-- info: 'TopComb.KnotTubePoint.continuousAt_fixedFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.continuousAt_fixedFrame

#check TopComb.KnotTubePoint.continuousAt_orbitFrame
/-- info: 'TopComb.KnotTubePoint.continuousAt_orbitFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotTubePoint.continuousAt_orbitFrame
