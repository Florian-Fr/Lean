import TopComb.LengthStructures.Overview

/-! # Axiom audit for length structures -/

#check @TopComb.LengthStructures.LengthStructure.exists_concat
/--
info: 'TopComb.LengthStructures.LengthStructure.exists_concat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.LengthStructure.exists_concat

#check @TopComb.LengthStructures.LengthStructure.signedLen_add
/--
info: 'TopComb.LengthStructures.LengthStructure.signedLen_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.LengthStructure.signedLen_add

#check @TopComb.LengthStructures.LengthStructure.pathEDist_triangle
/--
info: 'TopComb.LengthStructures.LengthStructure.pathEDist_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.LengthStructure.pathEDist_triangle

#check @TopComb.LengthStructures.LengthStructure.equivalence_accessible
/--
info: 'TopComb.LengthStructures.LengthStructure.equivalence_accessible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.LengthStructure.equivalence_accessible

#check @TopComb.LengthStructures.LengthStructure.continuousOn_toSpace
/--
info: 'TopComb.LengthStructures.LengthStructure.continuousOn_toSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.LengthStructure.continuousOn_toSpace

#check @TopComb.LengthStructures.LengthStructure.isCompatible_iff_continuous
/--
info: 'TopComb.LengthStructures.LengthStructure.isCompatible_iff_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.LengthStructure.isCompatible_iff_continuous

#check @TopComb.LengthStructures.LengthStructure.emetricSpace
/--
info: 'TopComb.LengthStructures.LengthStructure.emetricSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.LengthStructure.emetricSpace

#check @TopComb.LengthStructures.LengthStructure.instIsLengthSpaceSpace
/--
info: 'TopComb.LengthStructures.LengthStructure.instIsLengthSpaceSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.LengthStructure.instIsLengthSpaceSpace

#check @TopComb.LengthStructures.LengthStructure.len_eq_eVariationOn_toSpace
/--
info: 'TopComb.LengthStructures.LengthStructure.len_eq_eVariationOn_toSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.LengthStructure.len_eq_eVariationOn_toSpace

#check @TopComb.LengthStructures.isLowerSemicontinuous_ofMetric
/--
info: 'TopComb.LengthStructures.isLowerSemicontinuous_ofMetric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.isLowerSemicontinuous_ofMetric

#check @TopComb.LengthStructures.isLengthSpace_iff_exists_lengthStructure
/--
info: 'TopComb.LengthStructures.isLengthSpace_iff_exists_lengthStructure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.isLengthSpace_iff_exists_lengthStructure

#check @TopComb.LengthStructures.isStrictlyIntrinsic_iff_exists_lengthStructure
/--
info: 'TopComb.LengthStructures.isStrictlyIntrinsic_iff_exists_lengthStructure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.isStrictlyIntrinsic_iff_exists_lengthStructure

#check @TopComb.LengthStructures.locallyPathConnectedSpace_of_isLengthSpace
/--
info: 'TopComb.LengthStructures.locallyPathConnectedSpace_of_isLengthSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.locallyPathConnectedSpace_of_isLengthSpace

#check @TopComb.LengthStructures.connectedComponent_eq_finiteComponent
/--
info: 'TopComb.LengthStructures.connectedComponent_eq_finiteComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.connectedComponent_eq_finiteComponent

#check @TopComb.LengthStructures.isLengthSpace_iff_finiteComponent
/--
info: 'TopComb.LengthStructures.isLengthSpace_iff_finiteComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.isLengthSpace_iff_finiteComponent

#check @TopComb.LengthStructures.isStrictlyIntrinsic_iff_finiteComponent
/--
info: 'TopComb.LengthStructures.isStrictlyIntrinsic_iff_finiteComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.isStrictlyIntrinsic_iff_finiteComponent

#check @TopComb.LengthStructures.isStrictlyIntrinsic_iff_isGeodesicSpace
/--
info: 'TopComb.LengthStructures.isStrictlyIntrinsic_iff_isGeodesicSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.isStrictlyIntrinsic_iff_isGeodesicSpace

#check @TopComb.LengthStructures.LengthStructure.IsCompatible.comap
/--
info: 'TopComb.LengthStructures.LengthStructure.IsCompatible.comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.LengthStructure.IsCompatible.comap

#check @TopComb.LengthStructures.pathEDist_comap_ofMetric
/--
info: 'TopComb.LengthStructures.pathEDist_comap_ofMetric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.pathEDist_comap_ofMetric

#check @TopComb.LengthStructures.LengthStructure.pathEDist_penalize
/--
info: 'TopComb.LengthStructures.LengthStructure.pathEDist_penalize' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.LengthStructure.pathEDist_penalize

#check @TopComb.LengthStructures.LengthStructure.finsler
/--
info: 'TopComb.LengthStructures.LengthStructure.finsler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.LengthStructure.finsler

#check @TopComb.LengthStructures.LengthStructure.isCompatible_finsler
/--
info: 'TopComb.LengthStructures.LengthStructure.isCompatible_finsler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.LengthStructure.isCompatible_finsler

#check @TopComb.LengthStructures.LengthStructure.exists_mul_enorm_le_of_continuous
/--
info: 'TopComb.LengthStructures.LengthStructure.exists_mul_enorm_le_of_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.LengthStructure.exists_mul_enorm_le_of_continuous

#check @TopComb.LengthStructures.LengthStructure.isCompatible_conformal_of_continuous
/--
info: 'TopComb.LengthStructures.LengthStructure.isCompatible_conformal_of_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.LengthStructure.isCompatible_conformal_of_continuous

#check @TopComb.LengthStructures.LengthStructure.pathEDist_comap_conformal_one_of_convex
/--
info: 'TopComb.LengthStructures.LengthStructure.pathEDist_comap_conformal_one_of_convex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.LengthStructure.pathEDist_comap_conformal_one_of_convex

#check @TopComb.LengthStructures.pathEDist_axisParallel
/--
info: 'TopComb.LengthStructures.pathEDist_axisParallel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.pathEDist_axisParallel

#check @TopComb.LengthStructures.pathEDist_brokenLine
/--
info: 'TopComb.LengthStructures.pathEDist_brokenLine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.pathEDist_brokenLine

#check @TopComb.LengthStructures.brokenLine_len_parabola
/--
info: 'TopComb.LengthStructures.brokenLine_len_parabola' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.brokenLine_len_parabola

#check @TopComb.LengthStructures.eVariationOn_Icc_eq_iSup_partition
/--
info: 'TopComb.LengthStructures.eVariationOn_Icc_eq_iSup_partition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.eVariationOn_Icc_eq_iSup_partition

#check @TopComb.LengthStructures.tendsto_sum_of_mesh_tendsto_zero
/--
info: 'TopComb.LengthStructures.tendsto_sum_of_mesh_tendsto_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.tendsto_sum_of_mesh_tendsto_zero

#check @TopComb.LengthStructures.eVariationOn_comp_of_edist_eq_intrinsicEDist
/--
info: 'TopComb.LengthStructures.eVariationOn_comp_of_edist_eq_intrinsicEDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.eVariationOn_comp_of_edist_eq_intrinsicEDist

#check @TopComb.LengthStructures.intrinsicEDist_intrinsicEMetricSpace
/--
info: 'TopComb.LengthStructures.intrinsicEDist_intrinsicEMetricSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.intrinsicEDist_intrinsicEMetricSpace

#check @TopComb.LengthStructures.eVariationOn_eq_integral_of_tendsto_speed
/--
info: 'TopComb.LengthStructures.eVariationOn_eq_integral_of_tendsto_speed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.eVariationOn_eq_integral_of_tendsto_speed

#check @TopComb.LengthStructures.eVariationOn_eq_lintegral_of_differentiableOn
/--
info: 'TopComb.LengthStructures.eVariationOn_eq_lintegral_of_differentiableOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.eVariationOn_eq_lintegral_of_differentiableOn

#check @TopComb.LengthStructures.exists_edist_eq_and_edist_eq
/--
info: 'TopComb.LengthStructures.exists_edist_eq_and_edist_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.exists_edist_eq_and_edist_eq

#check @TopComb.LengthStructures.exists_edist_lt_and_edist_lt
/--
info: 'TopComb.LengthStructures.exists_edist_lt_and_edist_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.exists_edist_lt_and_edist_lt

#check @TopComb.LengthStructures.exists_edist_approx_half
/--
info: 'TopComb.LengthStructures.exists_edist_approx_half' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.exists_edist_approx_half

#check @TopComb.LengthStructures.exists_chain_sum_eq
/--
info: 'TopComb.LengthStructures.exists_chain_sum_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.exists_chain_sum_eq

#check @TopComb.LengthStructures.exists_chain_sum_lt
/--
info: 'TopComb.LengthStructures.exists_chain_sum_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.exists_chain_sum_lt

#check @TopComb.LengthStructures.infEDist_eball
/--
info: 'TopComb.LengthStructures.infEDist_eball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.infEDist_eball

#check @TopComb.LengthStructures.isStrictlyIntrinsic_iff_exists_midpoint
/--
info: 'TopComb.LengthStructures.isStrictlyIntrinsic_iff_exists_midpoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.isStrictlyIntrinsic_iff_exists_midpoint

#check @TopComb.LengthStructures.isLengthSpace_iff_exists_edist_approx_half
/--
info: 'TopComb.LengthStructures.isLengthSpace_iff_exists_edist_approx_half' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.isLengthSpace_iff_exists_edist_approx_half

#check @TopComb.LengthStructures.isLengthSpace_iff_exists_edist_chain
/--
info: 'TopComb.LengthStructures.isLengthSpace_iff_exists_edist_chain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.isLengthSpace_iff_exists_edist_chain

#check @TopComb.LengthStructures.isStrictlyIntrinsic_of_completeSpace
/--
info: 'TopComb.LengthStructures.isStrictlyIntrinsic_of_completeSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.isStrictlyIntrinsic_of_completeSpace

#check @TopComb.LengthStructures.isCompact_closedEBall_of_completeSpace
/--
info: 'TopComb.LengthStructures.isCompact_closedEBall_of_completeSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.isCompact_closedEBall_of_completeSpace

#check @TopComb.LengthStructures.lipschitzWith_of_locally
/--
info: 'TopComb.LengthStructures.lipschitzWith_of_locally' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.lipschitzWith_of_locally

#check @TopComb.LengthStructures.exists_intrinsicEDist_eq_edist
/--
info: 'TopComb.LengthStructures.exists_intrinsicEDist_eq_edist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.exists_intrinsicEDist_eq_edist

#check @TopComb.LengthStructures.intrinsicEDist_ne_top_of_isOpen
/--
info: 'TopComb.LengthStructures.intrinsicEDist_ne_top_of_isOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.intrinsicEDist_ne_top_of_isOpen

#check @TopComb.LengthStructures.isLengthSpace_of_isometry_of_denseRange
/--
info: 'TopComb.LengthStructures.isLengthSpace_of_isometry_of_denseRange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.isLengthSpace_of_isometry_of_denseRange

#check @TopComb.LengthStructures.isLengthSpace_of_compactSpace
/--
info: 'TopComb.LengthStructures.isLengthSpace_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.isLengthSpace_of_compactSpace

#check @TopComb.LengthStructures.isLengthSpace_of_tendstoUniformly
/--
info: 'TopComb.LengthStructures.isLengthSpace_of_tendstoUniformly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.isLengthSpace_of_tendstoUniformly

#check @TopComb.LengthStructures.two_le_eVariationOn
/--
info: 'TopComb.LengthStructures.two_le_eVariationOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthStructures.two_le_eVariationOn
