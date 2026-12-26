import TopComb.MetricVolume.Overview

/-! # Axiom audit: Riemannian volume and the Besikovitch inequality

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/MetricVolume.lean`.

Source: D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Sections 5.5 and
5.6. -/

#check @TopComb.MetricVolume.riemannianVolume_eq_euclideanHausdorffMeasure
#check @TopComb.MetricVolume.exists_edist_adaptedChart_le
#check @TopComb.MetricVolume.exists_riemannianEDist_le_edist_adaptedChart
#check @TopComb.MetricVolume.IsVolumeFunctional.eq_volume
#check @TopComb.MetricVolume.RiemannianSpace.isVolumeFunctional_volume
#check @TopComb.MetricVolume.RiemannianSpace.isLocalFunctional_volume
#check @TopComb.MetricVolume.exists_isVolumeFunctional_ne_volume
#check @TopComb.MetricVolume.exists_affineCube
#check @TopComb.MetricVolume.jacobian_eq_of_forall_image
#check @TopComb.MetricVolume.jacobian_eq_abs_det
#check @TopComb.MetricVolume.ae_mdifferentiableAt_of_locallyLipschitz
#check @TopComb.MetricVolume.lintegral_jacobian_eq_lintegral_encard
#check @TopComb.MetricVolume.lintegral_jacobian_eq_of_injOn
#check @TopComb.MetricVolume.riemannianVolume_image_eq_lintegral_jacobian
#check @TopComb.MetricVolume.euclideanHausdorffMeasure_image_le_lintegral_jacobian
#check @TopComb.MetricVolume.jacobian_le_prod
#check @TopComb.MetricVolume.volume_image_le_prod_mul
#check @TopComb.MetricVolume.exists_eq_of_le_on_faces
#check @TopComb.MetricVolume.prod_le_riemannianVolume_range
#check @TopComb.MetricVolume.prod_le_hausdorffMeasure_range
#check @TopComb.MetricVolume.prod_iInf_riemannianEDist_faces_le_riemannianVolume
#check @TopComb.MetricVolume.exists_cubeMetric_lt_riemannianVolume
#check @TopComb.MetricVolume.ncard_fibre_modEq_two
#check @TopComb.MetricVolume.degreeModTwo_eq_of_isRegularValue
#check @TopComb.MetricVolume.degreeModTwo_eq_of_homotopy
#check @TopComb.MetricVolume.surjective_of_degreeModTwo_ne_zero
#check @TopComb.MetricVolume.exists_contMDiff_homotopic_and_existsUnique_degreeModTwo
#check @TopComb.MetricVolume.degreeModTwo_id
#check @TopComb.MetricVolume.surjective_of_homotopy_id
#check @TopComb.MetricVolume.one_le_riemannianVolume_cube

/--
info: 'TopComb.MetricVolume.riemannianVolume_eq_euclideanHausdorffMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.riemannianVolume_eq_euclideanHausdorffMeasure

/--
info: 'TopComb.MetricVolume.exists_edist_adaptedChart_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.exists_edist_adaptedChart_le

/--
info: 'TopComb.MetricVolume.exists_riemannianEDist_le_edist_adaptedChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.exists_riemannianEDist_le_edist_adaptedChart

/--
info: 'TopComb.MetricVolume.IsVolumeFunctional.eq_volume' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.IsVolumeFunctional.eq_volume

/--
info: 'TopComb.MetricVolume.RiemannianSpace.isVolumeFunctional_volume' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.RiemannianSpace.isVolumeFunctional_volume

/--
info: 'TopComb.MetricVolume.RiemannianSpace.isLocalFunctional_volume' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.RiemannianSpace.isLocalFunctional_volume

/--
info: 'TopComb.MetricVolume.exists_isVolumeFunctional_ne_volume' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.exists_isVolumeFunctional_ne_volume

/--
info: 'TopComb.MetricVolume.exists_affineCube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.exists_affineCube

/--
info: 'TopComb.MetricVolume.jacobian_eq_of_forall_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.jacobian_eq_of_forall_image

/--
info: 'TopComb.MetricVolume.jacobian_eq_abs_det' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.jacobian_eq_abs_det

/--
info: 'TopComb.MetricVolume.ae_mdifferentiableAt_of_locallyLipschitz' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.ae_mdifferentiableAt_of_locallyLipschitz

/--
info: 'TopComb.MetricVolume.lintegral_jacobian_eq_lintegral_encard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.lintegral_jacobian_eq_lintegral_encard

/--
info: 'TopComb.MetricVolume.lintegral_jacobian_eq_of_injOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.lintegral_jacobian_eq_of_injOn

/--
info: 'TopComb.MetricVolume.riemannianVolume_image_eq_lintegral_jacobian' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.riemannianVolume_image_eq_lintegral_jacobian

/--
info: 'TopComb.MetricVolume.euclideanHausdorffMeasure_image_le_lintegral_jacobian' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.euclideanHausdorffMeasure_image_le_lintegral_jacobian

/--
info: 'TopComb.MetricVolume.jacobian_le_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.jacobian_le_prod

/--
info: 'TopComb.MetricVolume.volume_image_le_prod_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.volume_image_le_prod_mul

/--
info: 'TopComb.MetricVolume.exists_eq_of_le_on_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.exists_eq_of_le_on_faces

/--
info: 'TopComb.MetricVolume.prod_le_riemannianVolume_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.prod_le_riemannianVolume_range

/--
info: 'TopComb.MetricVolume.prod_le_hausdorffMeasure_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.prod_le_hausdorffMeasure_range

/--
info: 'TopComb.MetricVolume.prod_iInf_riemannianEDist_faces_le_riemannianVolume' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.prod_iInf_riemannianEDist_faces_le_riemannianVolume

/--
info: 'TopComb.MetricVolume.exists_cubeMetric_lt_riemannianVolume' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.exists_cubeMetric_lt_riemannianVolume

/--
info: 'TopComb.MetricVolume.ncard_fibre_modEq_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.ncard_fibre_modEq_two

/--
info: 'TopComb.MetricVolume.degreeModTwo_eq_of_isRegularValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.degreeModTwo_eq_of_isRegularValue

/--
info: 'TopComb.MetricVolume.degreeModTwo_eq_of_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.degreeModTwo_eq_of_homotopy

/--
info: 'TopComb.MetricVolume.surjective_of_degreeModTwo_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.surjective_of_degreeModTwo_ne_zero

/--
info: 'TopComb.MetricVolume.exists_contMDiff_homotopic_and_existsUnique_degreeModTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.exists_contMDiff_homotopic_and_existsUnique_degreeModTwo

/--
info: 'TopComb.MetricVolume.degreeModTwo_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.degreeModTwo_id

/--
info: 'TopComb.MetricVolume.surjective_of_homotopy_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.surjective_of_homotopy_id

/--
info: 'TopComb.MetricVolume.one_le_riemannianVolume_cube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricVolume.one_le_riemannianVolume_cube
