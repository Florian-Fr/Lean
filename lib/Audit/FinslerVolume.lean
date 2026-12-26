import TopComb.FinslerVolume.Overview

/-! # Axiom audit: volumes of Finsler manifolds

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/FinslerVolume.lean`.

Source: D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Sections 5.5.3 and
5.5.4. -/

#check @TopComb.FinslerVolume.IsNormVolume.circumscribedVolume_le
/--
info: 'TopComb.FinslerVolume.IsNormVolume.circumscribedVolume_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.IsNormVolume.circumscribedVolume_le

#check @TopComb.FinslerVolume.IsNormVolume.le_inscribedVolume
/--
info: 'TopComb.FinslerVolume.IsNormVolume.le_inscribedVolume' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.IsNormVolume.le_inscribedVolume

#check @TopComb.FinslerVolume.IsNormVolume.comassVolume_le
/--
info: 'TopComb.FinslerVolume.IsNormVolume.comassVolume_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.IsNormVolume.comassVolume_le

#check @TopComb.FinslerVolume.IsNormVolume.le_sqrt_pow_mul
/--
info: 'TopComb.FinslerVolume.IsNormVolume.le_sqrt_pow_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.IsNormVolume.le_sqrt_pow_mul

#check @TopComb.FinslerVolume.isLeast_volume_image
/--
info: 'TopComb.FinslerVolume.isLeast_volume_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.isLeast_volume_image

#check @TopComb.FinslerVolume.isGreatest_volume_image
/--
info: 'TopComb.FinslerVolume.isGreatest_volume_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.isGreatest_volume_image

#check @TopComb.FinslerVolume.isNormVolume_busemannVolume
/--
info: 'TopComb.FinslerVolume.isNormVolume_busemannVolume' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.isNormVolume_busemannVolume

#check @TopComb.FinslerVolume.isNormVolume_holmesThompsonVolume
/--
info: 'TopComb.FinslerVolume.isNormVolume_holmesThompsonVolume' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.isNormVolume_holmesThompsonVolume

#check @TopComb.FinslerVolume.inscribedVolume_cubeNorm_eq_mul
/--
info: 'TopComb.FinslerVolume.inscribedVolume_cubeNorm_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.inscribedVolume_cubeNorm_eq_mul

#check @TopComb.FinslerVolume.cubeNorm_volumes_lt
/--
info: 'TopComb.FinslerVolume.cubeNorm_volumes_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.cubeNorm_volumes_lt

#check @TopComb.FinslerVolume.normVolumes_pairwise_ne
/--
info: 'TopComb.FinslerVolume.normVolumes_pairwise_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.normVolumes_pairwise_ne

#check @TopComb.FinslerVolume.IsNormVolume.eq_of_le_one
/--
info: 'TopComb.FinslerVolume.IsNormVolume.eq_of_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.IsNormVolume.eq_of_le_one

#check @TopComb.FinslerVolume.comassVolume_mul_volume_eq
/--
info: 'TopComb.FinslerVolume.comassVolume_mul_volume_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.comassVolume_mul_volume_eq

#check @TopComb.FinslerVolume.isLeast_inscribedVolume
/--
info: 'TopComb.FinslerVolume.isLeast_inscribedVolume' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.isLeast_inscribedVolume

#check @TopComb.FinslerVolume.isGreatest_circumscribedVolume
/--
info: 'TopComb.FinslerVolume.isGreatest_circumscribedVolume' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.isGreatest_circumscribedVolume

#check @TopComb.FinslerVolume.norm_eq_of_isInscribed
/--
info: 'TopComb.FinslerVolume.norm_eq_of_isInscribed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.norm_eq_of_isInscribed

#check @TopComb.FinslerVolume.continuousOn_johnNorm
/--
info: 'TopComb.FinslerVolume.continuousOn_johnNorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.continuousOn_johnNorm

#check @TopComb.FinslerVolume.continuousOn_dualSeminorm
/--
info: 'TopComb.FinslerVolume.continuousOn_dualSeminorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.continuousOn_dualSeminorm

#check @TopComb.FinslerVolume.continuousOn_loewnerNorm
/--
info: 'TopComb.FinslerVolume.continuousOn_loewnerNorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.continuousOn_loewnerNorm

#check @TopComb.FinslerVolume.FinslerStructure.edist_le_of_norm_mfderiv_le
/--
info: 'TopComb.FinslerVolume.FinslerStructure.edist_le_of_norm_mfderiv_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.FinslerStructure.edist_le_of_norm_mfderiv_le

#check @TopComb.FinslerVolume.FinslerStructure.norm_mfderiv_le
/--
info: 'TopComb.FinslerVolume.FinslerStructure.norm_mfderiv_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.FinslerStructure.norm_mfderiv_le

#check @TopComb.FinslerVolume.FinslerStructure.volume_image
/--
info: 'TopComb.FinslerVolume.FinslerStructure.volume_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.FinslerStructure.volume_image

#check @TopComb.FinslerVolume.FinslerStructure.volume_ofRiemannian
/--
info: 'TopComb.FinslerVolume.FinslerStructure.volume_ofRiemannian' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.FinslerStructure.volume_ofRiemannian

#check @TopComb.FinslerVolume.FinslerStructure.isLeast_volume_isRiemannian
/--
info: 'TopComb.FinslerVolume.FinslerStructure.isLeast_volume_isRiemannian' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.FinslerStructure.isLeast_volume_isRiemannian

#check @TopComb.FinslerVolume.FinslerStructure.isGreatest_volume_isRiemannian
/--
info: 'TopComb.FinslerVolume.FinslerStructure.isGreatest_volume_isRiemannian' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.FinslerStructure.isGreatest_volume_isRiemannian

#check @TopComb.FinslerVolume.FinslerStructure.volume_holmesThompson_image
/--
info: 'TopComb.FinslerVolume.FinslerStructure.volume_holmesThompson_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.FinslerStructure.volume_holmesThompson_image

#check @TopComb.FinslerVolume.isFinslerVolume_volume
/--
info: 'TopComb.FinslerVolume.isFinslerVolume_volume' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.isFinslerVolume_volume

#check @TopComb.FinslerVolume.isLocalFinslerVolume_volume
/--
info: 'TopComb.FinslerVolume.isLocalFinslerVolume_volume' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.isLocalFinslerVolume_volume

#check @TopComb.FinslerVolume.IsFinslerVolume.apply_normedSpace
/--
info: 'TopComb.FinslerVolume.IsFinslerVolume.apply_normedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.IsFinslerVolume.apply_normedSpace

#check @TopComb.FinslerVolume.IsFinslerVolume.eq_volume
/--
info: 'TopComb.FinslerVolume.IsFinslerVolume.eq_volume' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.IsFinslerVolume.eq_volume

#check @TopComb.FinslerVolume.IsFinslerVolume.apply_region
/--
info: 'TopComb.FinslerVolume.IsFinslerVolume.apply_region' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.IsFinslerVolume.apply_region

#check @TopComb.FinslerVolume.IsFinslerVolume.le_sqrt_pow_mul
/--
info: 'TopComb.FinslerVolume.IsFinslerVolume.le_sqrt_pow_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.IsFinslerVolume.le_sqrt_pow_mul

#check @TopComb.FinslerVolume.IsNormedMeasureFamily.exists_isFinslerVolume
/--
info: 'TopComb.FinslerVolume.IsNormedMeasureFamily.exists_isFinslerVolume' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.IsNormedMeasureFamily.exists_isFinslerVolume

#check @TopComb.FinslerVolume.existsUnique_isFinslerVolume
/--
info: 'TopComb.FinslerVolume.existsUnique_isFinslerVolume' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FinslerVolume.existsUnique_isFinslerVolume
