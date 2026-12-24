module

import TopComb.TransformationGroups.KnotSpaceExamples.NormalOrientation
import TopComb.TransformationGroups.KnotSpaceExamples.LocallySmoothOrientation
import TopComb.TransformationGroups.KnotSpaceExamples.PlaneRegions
import TopComb.TransformationGroups.KnotSpaceExamples.HalfBallQuadrics
import TopComb.TransformationGroups.KnotSpaceExamples.HalfBallQuadricsSmooth
import TopComb.TransformationGroups.KnotSpaceExamples.QuadricExamples

/-! The theorems on the orientability of the fixed point set and on the affine quadrics over the
half ball in `TopComb/TransformationGroups/KnotSpaceExamples/`: each `#print axioms` is guarded to
list only Lean's three standard axioms. -/

#check TopComb.localOrientation_eq_or_eq_neg
/-- info: 'TopComb.localOrientation_eq_or_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localOrientation_eq_or_eq_neg

#check TopComb.EquivHopf.CupOriented.neg_left
/-- info: 'TopComb.EquivHopf.CupOriented.neg_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.CupOriented.neg_left

#check TopComb.EquivHopf.CupOriented.left_unique
/-- info: 'TopComb.EquivHopf.CupOriented.left_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.CupOriented.left_unique

#check TopComb.exists_left_orientation
/-- info: 'TopComb.exists_left_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_left_orientation

#check TopComb.localHomologyMap_comap_val
/-- info: 'TopComb.localHomologyMap_comap_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localHomologyMap_comap_val

#check TopComb.comap_apply_eq_of_localHomologyMap
/-- info: 'TopComb.comap_apply_eq_of_localHomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.comap_apply_eq_of_localHomologyMap

#check TopComb.localOrientationEquiv_comp_comap
/-- info: 'TopComb.localOrientationEquiv_comp_comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localOrientationEquiv_comp_comap

#check TopComb.localOrientationEquiv_eq_of_eq
/-- info: 'TopComb.localOrientationEquiv_eq_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localOrientationEquiv_eq_of_eq

#check TopComb.exists_localOrientation_of_embedding
/-- info: 'TopComb.exists_localOrientation_of_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_localOrientation_of_embedding

#check TopComb.nonempty_orientation_of_finrank_eq_zero
/-- info: 'TopComb.nonempty_orientation_of_finrank_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_orientation_of_finrank_eq_zero

#check TopComb.IsNormalChart.isOpenEmbedding_zeroChart
/-- info: 'TopComb.IsNormalChart.isOpenEmbedding_zeroChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNormalChart.isOpenEmbedding_zeroChart

#check TopComb.IsNormalChart.localOrientationEquiv_eq
/-- info: 'TopComb.IsNormalChart.localOrientationEquiv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNormalChart.localOrientationEquiv_eq

#check TopComb.nonempty_orientation_of_isNormalChart
/-- info: 'TopComb.nonempty_orientation_of_isNormalChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_orientation_of_isNormalChart

#check TopComb.exists_homotopy_of_directionMap
/-- info: 'TopComb.exists_homotopy_of_directionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopy_of_directionMap

#check TopComb.BoundaryCollar.boundaryEntry_eq_zero_iff
/-- info: 'TopComb.BoundaryCollar.boundaryEntry_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.boundaryEntry_eq_zero_iff

#check TopComb.BoundaryCollar.exists_isNormalChart_of_isLinearSlice
/-- info: 'TopComb.BoundaryCollar.exists_isNormalChart_of_isLinearSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_isNormalChart_of_isLinearSlice

#check TopComb.BoundaryCollar.pathConnectedSpace_compl_of_chartedSpace
/-- info: 'TopComb.BoundaryCollar.pathConnectedSpace_compl_of_chartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.pathConnectedSpace_compl_of_chartedSpace

#check TopComb.BoundaryCollar.nonempty_orientation_of_isLinearSlice
/-- info: 'TopComb.BoundaryCollar.nonempty_orientation_of_isLinearSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.nonempty_orientation_of_isLinearSlice

#check TopComb.BoundaryCollar.not_isLocallySmooth_of_isEmpty_orientation
/-- info: 'TopComb.BoundaryCollar.not_isLocallySmooth_of_isEmpty_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.not_isLocallySmooth_of_isEmpty_orientation

#check TopComb.norm_mul_direction
/-- info: 'TopComb.norm_mul_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_mul_direction

#check TopComb.direction_ofReal_mul
/-- info: 'TopComb.direction_ofReal_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.direction_ofReal_mul

#check TopComb.direction_coe
/-- info: 'TopComb.direction_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.direction_coe

#check TopComb.direction_eq
/-- info: 'TopComb.direction_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.direction_eq

#check TopComb.continuousOn_direction
/-- info: 'TopComb.continuousOn_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_direction

#check TopComb.circleDegree_eq_of_homotopy
/-- info: 'TopComb.circleDegree_eq_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleDegree_eq_of_homotopy

#check TopComb.exists_radial_parametrization
/-- info: 'TopComb.exists_radial_parametrization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_radial_parametrization

#check TopComb.exists_injOn_of_strictDeriv
/-- info: 'TopComb.exists_injOn_of_strictDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_injOn_of_strictDeriv

#check TopComb.exists_injOn_sub_mul
/-- info: 'TopComb.exists_injOn_sub_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_injOn_sub_mul

#check TopComb.exists_injOn_conj_sub_mul
/-- info: 'TopComb.exists_injOn_conj_sub_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_injOn_conj_sub_mul

#check TopComb.QuadricSpace.coe_smul
/-- info: 'TopComb.QuadricSpace.coe_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuadricSpace.coe_smul

#check TopComb.pairGram_reImPair_eq
/-- info: 'TopComb.pairGram_reImPair_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGram_reImPair_eq

#check TopComb.HalfBall.snd_le_sqrt
/-- info: 'TopComb.HalfBall.snd_le_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.snd_le_sqrt

#check TopComb.HalfBall.relHeight_nonneg
/-- info: 'TopComb.HalfBall.relHeight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.relHeight_nonneg

#check TopComb.HalfBall.relHeight_le_one
/-- info: 'TopComb.HalfBall.relHeight_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.relHeight_le_one

#check TopComb.HalfBall.sqrt_pos_of_norm_ne_one
/-- info: 'TopComb.HalfBall.sqrt_pos_of_norm_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.sqrt_pos_of_norm_ne_one

#check TopComb.HalfBall.snd_eq_zero_of_norm_eq_one
/-- info: 'TopComb.HalfBall.snd_eq_zero_of_norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.snd_eq_zero_of_norm_eq_one

#check TopComb.HalfBall.relHeight_eq_one_iff
/-- info: 'TopComb.HalfBall.relHeight_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.relHeight_eq_one_iff

#check TopComb.HalfBall.relHeight_eq_zero_iff
/-- info: 'TopComb.HalfBall.relHeight_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.relHeight_eq_zero_iff

#check TopComb.HalfBall.mem_cap_of_norm_eq_one
/-- info: 'TopComb.HalfBall.mem_cap_of_norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.mem_cap_of_norm_eq_one

#check TopComb.HalfBall.continuous_relHeight_mul
/-- info: 'TopComb.HalfBall.continuous_relHeight_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.continuous_relHeight_mul

#check TopComb.IsDiskRegion.norm_le
/-- info: 'TopComb.IsDiskRegion.norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.norm_le

#check TopComb.IsDiskRegion.radius_le
/-- info: 'TopComb.IsDiskRegion.radius_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.radius_le

#check TopComb.IsDiskRegion.le_radius
/-- info: 'TopComb.IsDiskRegion.le_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.le_radius

#check TopComb.IsDiskRegion.radius_of_norm_eq_one
/-- info: 'TopComb.IsDiskRegion.radius_of_norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.radius_of_norm_eq_one

#check TopComb.IsDiskRegion.sub_pos_of_norm_ne_one
/-- info: 'TopComb.IsDiskRegion.sub_pos_of_norm_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.sub_pos_of_norm_ne_one

#check TopComb.IsDiskRegion.radius_eq_norm_iff
/-- info: 'TopComb.IsDiskRegion.radius_eq_norm_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.radius_eq_norm_iff

#check TopComb.IsDiskRegion.radius_eq_iff
/-- info: 'TopComb.IsDiskRegion.radius_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.radius_eq_iff

#check TopComb.IsDiskRegion.continuous_radius
/-- info: 'TopComb.IsDiskRegion.continuous_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.continuous_radius

#check TopComb.IsDiskRegion.snd_pos_of_mem_zeros
/-- info: 'TopComb.IsDiskRegion.snd_pos_of_mem_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.snd_pos_of_mem_zeros

#check TopComb.IsDiskRegion.isGramFamily
/-- info: 'TopComb.IsDiskRegion.isGramFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.isGramFamily

#check TopComb.IsDiskRegion.eq_of_radius_eq
/-- info: 'TopComb.IsDiskRegion.eq_of_radius_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.eq_of_radius_eq

#check TopComb.IsDiskRegion.exists_radius_eq
/-- info: 'TopComb.IsDiskRegion.exists_radius_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.exists_radius_eq

#check TopComb.IsDiskRegion.snd_family
/-- info: 'TopComb.IsDiskRegion.snd_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.snd_family

#check TopComb.IsDiskRegion.norm_sq_quadricMap
/-- info: 'TopComb.IsDiskRegion.norm_sq_quadricMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.norm_sq_quadricMap

#check TopComb.IsDiskRegion.continuous_quadricMap
/-- info: 'TopComb.IsDiskRegion.continuous_quadricMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.continuous_quadricMap

#check TopComb.IsDiskRegion.bijective_quadricMap
/-- info: 'TopComb.IsDiskRegion.bijective_quadricMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.bijective_quadricMap

#check TopComb.IsDiskRegion.quadricHomeo_apply
/-- info: 'TopComb.IsDiskRegion.quadricHomeo_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.quadricHomeo_apply

#check TopComb.exists_disk_coordinate
/-- info: 'TopComb.exists_disk_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_disk_coordinate

#check TopComb.IsDiskRegion.bijOn_zeros
/-- info: 'TopComb.IsDiskRegion.bijOn_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.bijOn_zeros

#check TopComb.IsDiskRegion.finite_zeros
/-- info: 'TopComb.IsDiskRegion.finite_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.finite_zeros

#check TopComb.IsDiskRegion.ncard_zeros
/-- info: 'TopComb.IsDiskRegion.ncard_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.ncard_zeros

#check TopComb.IsDiskRegion.gramAngle_eq
/-- info: 'TopComb.IsDiskRegion.gramAngle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.gramAngle_eq

#check TopComb.IsDiskRegion.isUnit_inv
/-- info: 'TopComb.IsDiskRegion.isUnit_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.isUnit_inv

#check TopComb.IsDiskRegion.natAbs_inv_south
/-- info: 'TopComb.IsDiskRegion.natAbs_inv_south' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.natAbs_inv_south

#check TopComb.IsDiskRegion.exists_spaceOver
/-- info: 'TopComb.IsDiskRegion.exists_spaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiskRegion.exists_spaceOver

#check TopComb.norm_pow_sub_one_add_lt
/-- info: 'TopComb.norm_pow_sub_one_add_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_pow_sub_one_add_lt

#check TopComb.pow_sub_ofReal_ne_zero
/-- info: 'TopComb.pow_sub_ofReal_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pow_sub_ofReal_ne_zero

#check TopComb.ncard_zeros_powSubOne
/-- info: 'TopComb.ncard_zeros_powSubOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ncard_zeros_powSubOne

#check TopComb.exists_spaceOver_powSubOne
/-- info: 'TopComb.exists_spaceOver_powSubOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_spaceOver_powSubOne

#check TopComb.conjPoly_eq_zero_iff
/-- info: 'TopComb.conjPoly_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjPoly_eq_zero_iff

#check TopComb.contDiff_conjPoly
/-- info: 'TopComb.contDiff_conjPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_conjPoly

#check TopComb.exists_injOn_conjPoly
/-- info: 'TopComb.exists_injOn_conjPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_injOn_conjPoly

#check TopComb.exists_spaceOver_conjPoly
/-- info: 'TopComb.exists_spaceOver_conjPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_spaceOver_conjPoly

#check TopComb.exists_disjoint_finset_disk
/-- info: 'TopComb.exists_disjoint_finset_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_disjoint_finset_disk

#check TopComb.IsHalfBallBoundary.congr
/-- info: 'TopComb.IsHalfBallBoundary.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHalfBallBoundary.congr

#check TopComb.isHalfBallBoundary_sigmaSpace_iff
/-- info: 'TopComb.isHalfBallBoundary_sigmaSpace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHalfBallBoundary_sigmaSpace_iff

#check TopComb.nonempty_sigmaSpace_iff_isLeast
/-- info: 'TopComb.nonempty_sigmaSpace_iff_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_sigmaSpace_iff_isLeast

#check TopComb.infinite_fixedPoints_powSubOne_zero
/-- info: 'TopComb.infinite_fixedPoints_powSubOne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.infinite_fixedPoints_powSubOne_zero
