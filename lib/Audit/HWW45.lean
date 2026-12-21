module

import TopComb.HW.FKTProp5
import TopComb.HW.FKTProp4
import TopComb.HW.FKTLemma4
import TopComb.HW.FKTCollar
import TopComb.HW.FKTChart
import TopComb.HW.FKTFace
import TopComb.HW.FKTSlice
import TopComb.HW.FKTSliceWeber
import TopComb.HW.FKTCubeSphere
import TopComb.HW.FKTExterior
import TopComb.HW.FKTWeberGP
import TopComb.HW.FKTProduct
import TopComb.HW.FKTNbhdFn
import TopComb.HW.FKTWeberDisj
import TopComb.HW.FKTLemma6
import TopComb.HW.FKTL6Emb
import TopComb.HW.FKTL6Join
import TopComb.HW.FKTL6JoinBd
import TopComb.HW.FKTL6Move
import TopComb.HW.FKTL6Cone
import TopComb.HW.FKTL6Span
import TopComb.HW.FKTL6DM
import TopComb.HW.FKTL6DMSucc
import TopComb.HW.FKTL6Base
import TopComb.HW.FKTLemma6Main
import TopComb.HW.FKTTubeForm
import TopComb.HW.FKTExteriorProduct
import TopComb.HW.FKTLemma5Balls
import TopComb.HW.FKTLinkBall
import TopComb.HW.FKTLemma5Traces
import TopComb.HW.FKTLemma5Bottom
import TopComb.HW.FKTLemma5J
import TopComb.HW.FKTLemma5Pairs
import TopComb.HW.FKTLemma5Sub
import TopComb.HW.FKTSliceBall
import TopComb.HW.FKTSliceImage
import TopComb.HW.FKTSliceV
import TopComb.HW.FKTLemma5Props
import TopComb.HW.FKTLemma5Frontier
import TopComb.HW.FKTLemma5BC
import TopComb.HW.FKTLemma5Prop7

/-! # Axiom audit of the library: Step B of Weber's theorem, pieces W4–W6

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/HWW45.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

Step B of the PL Haefliger–Weber theorem (arXiv:2511.07636, Theorem 3.1) along Weber's §6: his
Lemma 5 (W4), Prop. 4 (W5) and Prop. 5 (W6). -/

#check @TopComb.HW.normal_suspCompl
/-- info: 'TopComb.HW.normal_suspCompl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.normal_suspCompl

#check @TopComb.HW.homotopic_iff_normal
/-- info: 'TopComb.HW.homotopic_iff_normal' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.homotopic_iff_normal

#check @TopComb.HW.homotopic_suspCompl
/-- info: 'TopComb.HW.homotopic_suspCompl' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.homotopic_suspCompl

#check @TopComb.HW.homotopic_of_homotopic_suspCompl
/-- info: 'TopComb.HW.homotopic_of_homotopic_suspCompl' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.homotopic_of_homotopic_suspCompl

#check @TopComb.HW.exists_homotopic_suspCompl
/-- info: 'TopComb.HW.exists_homotopic_suspCompl' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_homotopic_suspCompl

#check @TopComb.HW.weberProp5_rel
/-- info: 'TopComb.HW.weberProp5_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.weberProp5_rel

#check @TopComb.HW.weberProp4
/-- info: 'TopComb.HW.weberProp4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.weberProp4

#check @TopComb.HW.exists_relMove_model
/-- info: 'TopComb.HW.exists_relMove_model' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_relMove_model

#check @TopComb.HW.exists_disjoint_balls_model
/-- info: 'TopComb.HW.exists_disjoint_balls_model' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_disjoint_balls_model

#check @TopComb.HW.exists_sweep
/-- info: 'TopComb.HW.exists_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_sweep

#check @TopComb.HW.exists_le_mul_of_isPLOn
/-- info: 'TopComb.HW.exists_le_mul_of_isPLOn' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_le_mul_of_isPLOn

#check @TopComb.HW.exists_relBoundary_homeo
/-- info: 'TopComb.HW.exists_relBoundary_homeo' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_relBoundary_homeo

#check @TopComb.HW.exists_trace_with_face
/-- info: 'TopComb.HW.exists_trace_with_face' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_trace_with_face

#check @TopComb.HW.DimLE.preimage_affine
/-- info: 'TopComb.HW.DimLE.preimage_affine' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.DimLE.preimage_affine

#check @TopComb.HW.IsGaugeAt.isCompactPolyhedron_level
/-- info: 'TopComb.HW.IsGaugeAt.isCompactPolyhedron_level' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsGaugeAt.isCompactPolyhedron_level

#check @TopComb.HW.TubeFrame.isPiecewiseAffineOn_gauge
/-- info: 'TopComb.HW.TubeFrame.isPiecewiseAffineOn_gauge' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.isPiecewiseAffineOn_gauge

#check @TopComb.HW.isCompactPolyhedron_image_of_isSubOf
/-- info: 'TopComb.HW.isCompactPolyhedron_image_of_isSubOf' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isCompactPolyhedron_image_of_isSubOf

#check @TopComb.HW.eventually_radial_shell
/-- info: 'TopComb.HW.eventually_radial_shell' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.eventually_radial_shell

#check @TopComb.HW.eventually_weberCollar
/-- info: 'TopComb.HW.eventually_weberCollar' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.eventually_weberCollar

#check @TopComb.HW.exists_trace_star
/-- info: 'TopComb.HW.exists_trace_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_trace_star

#check @TopComb.HW.far_ray_inj
/-- info: 'TopComb.HW.far_ray_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.far_ray_inj

#check @TopComb.HW.exists_far_of_mem
/-- info: 'TopComb.HW.exists_far_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_far_of_mem

#check @TopComb.HW.exists_apex_family
/-- info: 'TopComb.HW.exists_apex_family' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_apex_family

#check @TopComb.HW.exists_trace_far
/-- info: 'TopComb.HW.exists_trace_far' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_trace_far

#check @TopComb.HW.isCentre_bary
/-- info: 'TopComb.HW.isCentre_bary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isCentre_bary

#check @TopComb.HW.exists_homExt_eps
/-- info: 'TopComb.HW.exists_homExt_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_homExt_eps

#check @TopComb.HW.homExt_lineMap
/-- info: 'TopComb.HW.homExt_lineMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.homExt_lineMap

#check @TopComb.HW.one_le_homExt_iff
/-- info: 'TopComb.HW.one_le_homExt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.one_le_homExt_iff

#check @TopComb.HW.isPiecewiseAffineOn_homExt
/-- info: 'TopComb.HW.isPiecewiseAffineOn_homExt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isPiecewiseAffineOn_homExt

#check @TopComb.HW.isCentre_carrier
/-- info: 'TopComb.HW.isCentre_carrier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isCentre_carrier

#check @TopComb.HW.exists_trace_face
/-- info: 'TopComb.HW.exists_trace_face' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_trace_face

#check @TopComb.HW.lineMap_mem_weberSlice
/-- info: 'TopComb.HW.lineMap_mem_weberSlice' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.lineMap_mem_weberSlice

#check @TopComb.HW.mem_of_mem_weberSlice
/-- info: 'TopComb.HW.mem_of_mem_weberSlice' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.mem_of_mem_weberSlice

#check @TopComb.HW.image_weberSlice_inter_subset
/-- info: 'TopComb.HW.image_weberSlice_inter_subset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.image_weberSlice_inter_subset

#check @TopComb.HW.exists_trace_of_chart_gp
/-- info: 'TopComb.HW.exists_trace_of_chart_gp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_trace_of_chart_gp

#check @TopComb.HW.exists_trace_of_chart
/-- info: 'TopComb.HW.exists_trace_of_chart' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_trace_of_chart

#check @TopComb.HW.exists_farChart
/-- info: 'TopComb.HW.exists_farChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_farChart

#check @TopComb.HW.image_convexHull_projMap
/-- info: 'TopComb.HW.image_convexHull_projMap' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.image_convexHull_projMap

#check @TopComb.HW.injOn_convexHull_projMap
/-- info: 'TopComb.HW.injOn_convexHull_projMap' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.injOn_convexHull_projMap

#check @TopComb.HW.exists_pwProj_interp
/-- info: 'TopComb.HW.exists_pwProj_interp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_pwProj_interp

#check @TopComb.HW.oppProj_lineMap
/-- info: 'TopComb.HW.oppProj_lineMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.oppProj_lineMap

#check @TopComb.HW.radFar_spec
/-- info: 'TopComb.HW.radFar_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.radFar_spec

#check @TopComb.HW.exists_trace_slice
/-- info: 'TopComb.HW.exists_trace_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_trace_slice

#check @TopComb.HW.outerSlice_eq
/-- info: 'TopComb.HW.outerSlice_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.outerSlice_eq

#check @TopComb.HW.exists_trace_slice_face
/-- info: 'TopComb.HW.exists_trace_slice_face' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_trace_slice_face

#check @TopComb.HW.face_subset_affineSpan
/-- info: 'TopComb.HW.face_subset_affineSpan' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.face_subset_affineSpan

#check @TopComb.HW.exists_add_smul_mem_convexHull
/-- info: 'TopComb.HW.exists_add_smul_mem_convexHull' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_add_smul_mem_convexHull

#check @TopComb.HW.bary_ne_zero_iff
/-- info: 'TopComb.HW.bary_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.bary_ne_zero_iff

#check @TopComb.HW.exists_wedge
/-- info: 'TopComb.HW.exists_wedge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_wedge

#check @TopComb.HW.sum_sdiff_pos_of_link
/-- info: 'TopComb.HW.sum_sdiff_pos_of_link' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.sum_sdiff_pos_of_link

#check @TopComb.HW.injOn_oppProj_link
/-- info: 'TopComb.HW.injOn_oppProj_link' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.injOn_oppProj_link

#check @TopComb.HW.subset_image_oppProj_link
/-- info: 'TopComb.HW.subset_image_oppProj_link' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.subset_image_oppProj_link

#check @TopComb.HW.TubeFrame.isCompactPolyhedron_link
/-- info: 'TopComb.HW.TubeFrame.isCompactPolyhedron_link' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.isCompactPolyhedron_link

#check @TopComb.HW.exists_trace_slice_weber
/-- info: 'TopComb.HW.exists_trace_slice_weber' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_trace_slice_weber

#check @TopComb.IsCompactPolyhedron.inter_isConvexPolyhedron
/-- info: 'TopComb.IsCompactPolyhedron.inter_isConvexPolyhedron' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCompactPolyhedron.inter_isConvexPolyhedron

#check @TopComb.HW.exists_pl_cubeRad
/-- info: 'TopComb.HW.exists_pl_cubeRad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_pl_cubeRad

#check @TopComb.HW.exists_trace_cubeSphere
/-- info: 'TopComb.HW.exists_trace_cubeSphere' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_trace_cubeSphere

#check @TopComb.HW.TubeFrame.sec_mem_link
/-- info: 'TopComb.HW.TubeFrame.sec_mem_link' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.sec_mem_link

#check @TopComb.HW.TubeFrame.sec_ω_of_mem_link
/-- info: 'TopComb.HW.TubeFrame.sec_ω_of_mem_link' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.sec_ω_of_mem_link

#check @TopComb.HW.TubeFrame.exists_trace_link
/-- info: 'TopComb.HW.TubeFrame.exists_trace_link' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.exists_trace_link

#check @TopComb.HW.sweepMap_eq_projMap
/-- info: 'TopComb.HW.sweepMap_eq_projMap' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.sweepMap_eq_projMap

#check @TopComb.HW.exists_trace_exterior
/-- info: 'TopComb.HW.exists_trace_exterior' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_trace_exterior

#check @TopComb.HW.TubeFrame.dimLE_inter_link
/-- info: 'TopComb.HW.TubeFrame.dimLE_inter_link' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.dimLE_inter_link

#check @TopComb.HW.dimLE_image_face_link
/-- info: 'TopComb.HW.dimLE_image_face_link' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.dimLE_image_face_link

#check @TopComb.HW.TubeFrame.convex_gauge_le
/-- info: 'TopComb.HW.TubeFrame.convex_gauge_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.convex_gauge_le

#check @TopComb.HW.IsGaugeAt.inter_interior_eq_empty
/-- info: 'TopComb.HW.IsGaugeAt.inter_interior_eq_empty' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsGaugeAt.inter_interior_eq_empty

#check @TopComb.HW.exists_trace_link_weber
/-- info: 'TopComb.HW.exists_trace_link_weber' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_trace_link_weber

#check @TopComb.HW.weber_vi
/-- info: 'TopComb.HW.weber_vi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.weber_vi

#check @TopComb.HW.exists_trace_exterior_weber
/-- info: 'TopComb.HW.exists_trace_exterior_weber' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_trace_exterior_weber

#check @TopComb.HW.weber_vii
/-- info: 'TopComb.HW.weber_vii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.weber_vii

#check @TopComb.HW.weber_gp_arith
/-- info: 'TopComb.HW.weber_gp_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.weber_gp_arith

#check @TopComb.HW.cylCap_props
/-- info: 'TopComb.HW.cylCap_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.cylCap_props

#check @TopComb.HW.dimLE_cylCap
/-- info: 'TopComb.HW.dimLE_cylCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.dimLE_cylCap

#check @TopComb.HW.SliceRadial.slice_rescale_subset
/-- info: 'TopComb.HW.SliceRadial.slice_rescale_subset' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.SliceRadial.slice_rescale_subset

#check @TopComb.HW.SliceRadial.subset_slice_rescale
/-- info: 'TopComb.HW.SliceRadial.subset_slice_rescale' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.SliceRadial.subset_slice_rescale

#check @TopComb.HW.SliceRadial.mem_slice
/-- info: 'TopComb.HW.SliceRadial.mem_slice' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.SliceRadial.mem_slice

#check @TopComb.HW.exists_trace_face_product
/-- info: 'TopComb.HW.exists_trace_face_product' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_trace_face_product

#check @TopComb.HW.exists_trace_slice_product
/-- info: 'TopComb.HW.exists_trace_slice_product' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_trace_slice_product

#check @TopComb.RelRegNbhd.IsTwoSidedCollar.half
/-- info: 'TopComb.RelRegNbhd.IsTwoSidedCollar.half' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRegNbhd.IsTwoSidedCollar.half

#check @TopComb.HW.isPLInteriorPoint_of_mem_interior
/-- info: 'TopComb.HW.isPLInteriorPoint_of_mem_interior' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isPLInteriorPoint_of_mem_interior

#check @TopComb.HW.isPLManifold_closedBall
/-- info: 'TopComb.HW.isPLManifold_closedBall' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isPLManifold_closedBall

#check @TopComb.HW.isNbhdFn_collarFn
/-- info: 'TopComb.HW.isNbhdFn_collarFn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isNbhdFn_collarFn

#check @TopComb.HW.eventually_relSublevel_ball_of_product
/-- info: 'TopComb.HW.eventually_relSublevel_ball_of_product' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.eventually_relSublevel_ball_of_product

#check @TopComb.HW.image_inter_inter_subset
/-- info: 'TopComb.HW.image_inter_inter_subset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.image_inter_inter_subset

#check @TopComb.HW.image_face_inter_link_eq_empty
/-- info: 'TopComb.HW.image_face_inter_link_eq_empty' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.image_face_inter_link_eq_empty

#check @TopComb.HW.disjoint_image_outerSlice
/-- info: 'TopComb.HW.disjoint_image_outerSlice' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.disjoint_image_outerSlice

#check @TopComb.HW.disjoint_link_of_inter
/-- info: 'TopComb.HW.disjoint_link_of_inter' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.disjoint_link_of_inter

#check @TopComb.HW.disjoint_union_of_inter
/-- info: 'TopComb.HW.disjoint_union_of_inter' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.disjoint_union_of_inter

#check @TopComb.HW.weber_vi_disjoint
/-- info: 'TopComb.HW.weber_vi_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.weber_vi_disjoint

#check @TopComb.HW.weber_vii_disjoint
/-- info: 'TopComb.HW.weber_vii_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.weber_vii_disjoint

#check @TopComb.HW.prop7_face_hyps
/-- info: 'TopComb.HW.prop7_face_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.prop7_face_hyps

#check @TopComb.HW.isPiecewiseAffineOn_biUnion_face
/-- info: 'TopComb.HW.isPiecewiseAffineOn_biUnion_face' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isPiecewiseAffineOn_biUnion_face

#check @TopComb.HW.starMove_eqOn
/-- info: 'TopComb.HW.starMove_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.starMove_eqOn

#check @TopComb.HW.injOn_starMove
/-- info: 'TopComb.HW.injOn_starMove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.injOn_starMove

#check @TopComb.HW.clean_starMove
/-- info: 'TopComb.HW.clean_starMove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.clean_starMove

#check @TopComb.HW.winv_starMove
/-- info: 'TopComb.HW.winv_starMove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.winv_starMove

#check @TopComb.HW.support_inter_subset
/-- info: 'TopComb.HW.support_inter_subset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.support_inter_subset

#check @TopComb.HW.inter_coneSet
/-- info: 'TopComb.HW.inter_coneSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.inter_coneSet

#check @TopComb.HW.TubeFrame.inter_joinSet_base
/-- info: 'TopComb.HW.TubeFrame.inter_joinSet_base' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.inter_joinSet_base

#check @TopComb.HW.TubeFrame.weber_lemma6_one
/-- info: 'TopComb.HW.TubeFrame.weber_lemma6_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.weber_lemma6_one

#check @TopComb.HW.weber_lemma6_two
/-- info: 'TopComb.HW.weber_lemma6_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.weber_lemma6_two

#check @TopComb.HW.weber_lemma6_two_of_concl
/-- info: 'TopComb.HW.weber_lemma6_two_of_concl' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.weber_lemma6_two_of_concl

#check @TopComb.HW.WeberLemma5Concl

/-! ### The input of Lemma 6 (`HW/FKTL6Emb.lean`) -/

/-- info: 'TopComb.HW.IsStdBallPair.exists_cubeChart' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsStdBallPair.exists_cubeChart

/-- info: 'TopComb.HW.exists_relEmb_of_isProperBallPair' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_relEmb_of_isProperBallPair

/-- info: 'TopComb.HW.joinSet_eq_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.joinSet_eq_image

/-- info: 'TopComb.HW.joinIntEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.joinIntEquiv

/-- info: 'TopComb.HW.IsPLSphere.joinInt_ball' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsPLSphere.joinInt_ball

/-- info: 'TopComb.HW.IsPLBallE.joinInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsPLBallE.joinInt

/-! ### Boundaries of internal joins (`HW/FKTL6JoinBd.lean`) -/

/-- info: 'TopComb.HW.exists_joinChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_joinChart

/-- info: 'TopComb.HW.plBoundary_joinSet_ball' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.plBoundary_joinSet_ball

/-- info: 'TopComb.HW.plBoundary_joinSet_sphere' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.plBoundary_joinSet_sphere

/-- info: 'TopComb.HW.IsJoinInj.inter_joinSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsJoinInj.inter_joinSet

/-- info: 'TopComb.HW.IsProperBallPair.joinSet_sphere' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsProperBallPair.joinSet_sphere

/-- info: 'TopComb.HW.IsProperBallPair.joinSet_sphere_std' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsProperBallPair.joinSet_sphere_std

/-- info: 'TopComb.HW.TubeFrame.isJoinInj_base' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.isJoinInj_base

/-! ### The move rel `∂` (`HW/FKTL6Move.lean`) -/

/-- info: 'TopComb.HW.exists_relMove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_relMove

/-- info: 'TopComb.HW.isPLOn_union_of_eq_id' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isPLOn_union_of_eq_id

/-- info: 'TopComb.HW.exists_coneMove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_coneMove

/-- info: 'TopComb.HW.IsGaugeAt.cone_conditions' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsGaugeAt.cone_conditions

/-- info: 'TopComb.HW.exists_weberMove' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_weberMove

/-! ### Spanning balls from maps of cubes (`HW/FKTL6Span.lean`) -/

/-- info: 'TopComb.HW.isPLBallE_image_cube' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isPLBallE_image_cube

/-- info: 'TopComb.HW.exists_properBall_of_relMap' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_properBall_of_relMap

/-- info: 'TopComb.HW.continuousOn_spanPath' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.continuousOn_spanPath

/-- info: 'TopComb.HW.exists_properBall_of_homotopy' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_properBall_of_homotopy

/-- info: 'TopComb.HW.exists_newBall_of_linkHomotopy' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_newBall_of_linkHomotopy

/-! ### The disjoining move for `r = 0` (`HW/FKTL6DM.lean`) -/

/-- info: 'TopComb.HW.IsPLHomeoPair.mem_plBoundary_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsPLHomeoPair.mem_plBoundary_iff

/-- info: 'TopComb.HW.exists_disjoiningMove_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_disjoiningMove_zero

/-! ### The join model of `Δ * B` (`HW/FKTL6Desc.lean`, `HW/FKTL6Model.lean`) -/

/-- info: 'TopComb.HW.continuousOn_of_comp_image' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.continuousOn_of_comp_image

/-- info: 'TopComb.HW.continuousOn_invFunOn_image' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.continuousOn_invFunOn_image

/-- info: 'TopComb.HW.IsJoinInj.coords' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsJoinInj.coords

/-- info: 'TopComb.HW.IsJoinInj.mem_of_mem_joinSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsJoinInj.mem_of_mem_joinSet

/-- info: 'TopComb.HW.IsJoinModel.continuous_joinModel' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsJoinModel.continuous_joinModel

/-- info: 'TopComb.HW.IsJoinModel.joinModel_mem_left_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsJoinModel.joinModel_mem_left_iff

/-- info: 'TopComb.HW.IsJoinModel.joinModel_mem_q_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsJoinModel.joinModel_mem_q_iff

/-- info: 'TopComb.HW.IsJoinModel.injOn_joinModel' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsJoinModel.injOn_joinModel

/-- info: 'TopComb.HW.IsJoinModel.image_joinModel' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsJoinModel.image_joinModel

/-- info: 'TopComb.HW.IsJoinModel.tendsto_joinModel' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsJoinModel.tendsto_joinModel

/-- info: 'TopComb.HW.IsJoinModel.continuousOn_jinv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsJoinModel.continuousOn_jinv

/-- info: 'TopComb.HW.IsJoinModel.continuousOn_jw' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsJoinModel.continuousOn_jw

/-! ### The link step for `r ≥ 1` (`HW/FKTL6Link.lean`, `HW/FKTL6Desusp.lean`,
`HW/FKTL6LinkMove.lean`) -/

/-- info: 'TopComb.HW.exists_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_level

/-- info: 'TopComb.HW.exists_linkTheta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_linkTheta

/-- info: 'TopComb.HW.agreeAlong_trans_const' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.agreeAlong_trans_const

/-- info: 'TopComb.HW.exists_linkEmb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_linkEmb

/-- info: 'TopComb.HW.image_joinModel_suspCube' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.image_joinModel_suspCube

/-- info: 'TopComb.HW.exists_linkMove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_linkMove

/-! ### The disjoining move for `r ≥ 1` (`HW/FKTL6DMSucc.lean`) -/

/-- info: 'TopComb.HW.IsJoinInj.inter_joinSet_right' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsJoinInj.inter_joinSet_right

/-- info: 'TopComb.HW.exists_disjoiningMove_succ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_disjoiningMove_succ

/-! ### Weber's Lemma 6 (`HW/FKTL6Base.lean`, `HW/FKTLemma6Main.lean`) -/

#check @TopComb.HW.WeberLemma5Props
#check @TopComb.HW.WeberTubeForm
#check @TopComb.HW.WeberLemma5Extra
#check @TopComb.HW.IsLemma6Move

/-- info: 'TopComb.HW.joinSet_empty_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.joinSet_empty_left

/-- info: 'TopComb.HW.TubeFrame.baseMap_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.baseMap_eq

/-- info: 'TopComb.HW.TubeFrame.isPLSphere_base' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.isPLSphere_base

/-- info: 'TopComb.HW.TubeFrame.base_eq_empty' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.base_eq_empty

/-- info: 'TopComb.HW.TubeFrame.link_inter_joinSet_base' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.link_inter_joinSet_base

/-- info: 'TopComb.HW.fix_apex_of_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.fix_apex_of_cone

/-- info: 'TopComb.HW.IsGaugeAt.move_cone' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsGaugeAt.move_cone

/-- info: 'TopComb.HW.fix_cone_of_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.fix_cone_of_fix

/-- info: 'TopComb.HW.fix_plBoundary_of_fix_compl' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.fix_plBoundary_of_fix_compl

/-- info: 'TopComb.HW.exists_lemma6Move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_lemma6Move

/-- info: 'TopComb.HW.isStarMove_of_move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isStarMove_of_move

#check @TopComb.HW.weber_lemma6
/-- info: 'TopComb.HW.weber_lemma6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.weber_lemma6

#check @TopComb.HW.exists_weberTubeForm
#check @TopComb.HW.weber_lemma6_of_subdiv

/-- info: 'TopComb.HW.FarCond.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.FarCond.mono

/-- info: 'TopComb.HW.TubeFrame.base_subset_image' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.base_subset_image

/-- info: 'TopComb.HW.injOn_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.injOn_good

/-- info: 'TopComb.HW.image_joinSet_subset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.image_joinSet_subset

/-- info: 'TopComb.HW.clean_of_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.clean_of_star

/-- info: 'TopComb.HW.exists_weberTubeForm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_weberTubeForm

/-- info: 'TopComb.HW.weber_lemma6_of_subdiv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.weber_lemma6_of_subdiv

#check @TopComb.HW.exists_trace_exterior_product

/-- info: 'TopComb.HW.exists_trace_exterior_bdd' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_trace_exterior_bdd

/-- info: 'TopComb.HW.exists_trace_exterior_product' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_trace_exterior_product

#check @TopComb.HW.isPLBallE_of_isSublevelBall
/-- info: 'TopComb.HW.isPLBallE_of_isSublevelBall' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isPLBallE_of_isSublevelBall

#check @TopComb.HW.eventually_sublevel_ball
/-- info: 'TopComb.HW.eventually_sublevel_ball' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.eventually_sublevel_ball

#check @TopComb.HW.eventually_sublevel_properPair
/-- info: 'TopComb.HW.eventually_sublevel_properPair' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.eventually_sublevel_properPair

#check @TopComb.HW.IsPLSphere.isPLInteriorPoint
/-- info: 'TopComb.HW.IsPLSphere.isPLInteriorPoint' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsPLSphere.isPLInteriorPoint

#check @TopComb.HW.TubeFrame.isPLSphere_link
/-- info: 'TopComb.HW.TubeFrame.isPLSphere_link' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.isPLSphere_link

#check @TopComb.HW.TubeFrame.exists_weberB
/-- info: 'TopComb.HW.TubeFrame.exists_weberB' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.exists_weberB

#check @TopComb.HW.exists_weberE
/-- info: 'TopComb.HW.exists_weberE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_weberE

#check @TopComb.HW.isPLBallE_face
/-- info: 'TopComb.HW.isPLBallE_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isPLBallE_face

#check @TopComb.HW.notMem_plBoundary_face
/-- info: 'TopComb.HW.notMem_plBoundary_face' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.notMem_plBoundary_face

#check @TopComb.HW.isPLInteriorPoint_of_notMem_plBoundary
/-- info: 'TopComb.HW.isPLInteriorPoint_of_notMem_plBoundary' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isPLInteriorPoint_of_notMem_plBoundary

#check @TopComb.HW.exists_linkBall_weber
/-- info: 'TopComb.HW.exists_linkBall_weber' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_linkBall_weber

#check @TopComb.HW.exists_linkBall_point
/-- info: 'TopComb.HW.exists_linkBall_point' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_linkBall_point

#check @TopComb.HW.SliceRadial.mem_projR
/-- info: 'TopComb.HW.SliceRadial.mem_projR' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.SliceRadial.mem_projR

#check @TopComb.HW.RelRegNbhd.IsTwoSidedCollar.mem_cyl_of_product
/-- info: 'TopComb.HW.RelRegNbhd.IsTwoSidedCollar.mem_cyl_of_product' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.RelRegNbhd.IsTwoSidedCollar.mem_cyl_of_product

#check @TopComb.HW.exists_weberTraces
/-- info: 'TopComb.HW.exists_weberTraces' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_weberTraces

#check @TopComb.HW.TubeFrame.isPLSphere_level
/-- info: 'TopComb.HW.TubeFrame.isPLSphere_level' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.isPLSphere_level

#check @TopComb.HW.TubeFrame.eventually_bottom_ball
/-- info: 'TopComb.HW.TubeFrame.eventually_bottom_ball' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.eventually_bottom_ball

#check @TopComb.HW.IsCompactPolyhedron.isPolyhedron
/-- info: 'TopComb.HW.IsCompactPolyhedron.isPolyhedron' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsCompactPolyhedron.isPolyhedron

#check @TopComb.HW.mem_frontier_of_tendsto
/-- info: 'TopComb.HW.mem_frontier_of_tendsto' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.mem_frontier_of_tendsto

#check @TopComb.HW.isPLBallE_union_collar
/-- info: 'TopComb.HW.isPLBallE_union_collar' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isPLBallE_union_collar

#check @TopComb.HW.eventually_weberE_properPair
/-- info: 'TopComb.HW.eventually_weberE_properPair' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.eventually_weberE_properPair

#check @TopComb.HW.isProperBallPair_crossBall_prod
/-- info: 'TopComb.HW.isProperBallPair_crossBall_prod' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isProperBallPair_crossBall_prod

#check @TopComb.HW.isProperBallPair_slab
/-- info: 'TopComb.HW.isProperBallPair_slab' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isProperBallPair_slab

#check @TopComb.HW.isProperBallPair_union_collar
/-- info: 'TopComb.HW.isProperBallPair_union_collar' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isProperBallPair_union_collar

#check @TopComb.HW.unionCollar_facts
/-- info: 'TopComb.HW.unionCollar_facts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.unionCollar_facts

#check @TopComb.RelRegNbhd.IsTwoSidedCollar.restrict
/-- info: 'TopComb.RelRegNbhd.IsTwoSidedCollar.restrict' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRegNbhd.IsTwoSidedCollar.restrict

#check @TopComb.RelRegNbhd.IsTwoSidedCollar.mem_iff_of_restrict
/-- info: 'TopComb.RelRegNbhd.IsTwoSidedCollar.mem_iff_of_restrict' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRegNbhd.IsTwoSidedCollar.mem_iff_of_restrict

#check @TopComb.HW.notMem_plBoundary_image
/-- info: 'TopComb.HW.notMem_plBoundary_image' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.notMem_plBoundary_image

#check @TopComb.HW.image_face_facts
/-- info: 'TopComb.HW.image_face_facts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.image_face_facts

#check @TopComb.HW.weberSlice_ball
/-- info: 'TopComb.HW.weberSlice_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.weberSlice_ball

#check @TopComb.HW.exists_slice_image
/-- info: 'TopComb.HW.exists_slice_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_slice_image

#check @TopComb.HW.exists_sliceV_weber
/-- info: 'TopComb.HW.exists_sliceV_weber' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_sliceV_weber

#check @TopComb.HW.faceV_collar
/-- info: 'TopComb.HW.faceV_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.faceV_collar

#check @TopComb.HW.TubeFrame.joinSet_base_ball
/-- info: 'TopComb.HW.TubeFrame.joinSet_base_ball' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.joinSet_base_ball

#check @TopComb.HW.eventually_weberLemma5Props
/-- info: 'TopComb.HW.eventually_weberLemma5Props' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.eventually_weberLemma5Props

#check @TopComb.HW.TubeFrame.base_subset_closure_compl
/-- info: 'TopComb.HW.TubeFrame.base_subset_closure_compl' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.base_subset_closure_compl

#check @TopComb.HW.notMem_plBoundary_of_subset
/-- info: 'TopComb.HW.notMem_plBoundary_of_subset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.notMem_plBoundary_of_subset

#check @TopComb.HW.mem_plBoundary_union_collar_side
/-- info: 'TopComb.HW.mem_plBoundary_union_collar_side' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.mem_plBoundary_union_collar_side

#check @TopComb.HW.IsGaugeAt.isConeInjective
/-- info: 'TopComb.HW.IsGaugeAt.isConeInjective' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsGaugeAt.isConeInjective

#check @TopComb.HW.isCompact_coneSet
/-- info: 'TopComb.HW.isCompact_coneSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isCompact_coneSet

#check @TopComb.HW.isPLBallE_union_coneSet
/-- info: 'TopComb.HW.isPLBallE_union_coneSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isPLBallE_union_coneSet

#check @TopComb.HW.inter_closure_diff_union_coneSet
/-- info: 'TopComb.HW.inter_closure_diff_union_coneSet' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.inter_closure_diff_union_coneSet

#check @TopComb.HW.weberLemma5Extra_frontier
/-- info: 'TopComb.HW.weberLemma5Extra_frontier' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.weberLemma5Extra_frontier

#check @TopComb.HW.TubeFrame.isProperBallPair_joinSet_base_link
/-- info: 'TopComb.HW.TubeFrame.isProperBallPair_joinSet_base_link' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.isProperBallPair_joinSet_base_link

#check @TopComb.HW.TubeFrame.isProperBallPair_joinSet_base_join
/-- info: 'TopComb.HW.TubeFrame.isProperBallPair_joinSet_base_join' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.isProperBallPair_joinSet_base_join

#check @TopComb.HW.TubeFrame.notMem_closure_compl_joinSet
/-- info: 'TopComb.HW.TubeFrame.notMem_closure_compl_joinSet' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.notMem_closure_compl_joinSet

#check @TopComb.HW.TubeFrame.joinSet_base_inter_of_link
/-- info: 'TopComb.HW.TubeFrame.joinSet_base_inter_of_link' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.joinSet_base_inter_of_link

#check @TopComb.HW.TubeFrame.joinSet_base_inter_of_join
/-- info: 'TopComb.HW.TubeFrame.joinSet_base_inter_of_join' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.joinSet_base_inter_of_join

#check @TopComb.HW.eventually_unionCollar_properPair
/-- info: 'TopComb.HW.eventually_unionCollar_properPair' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.eventually_unionCollar_properPair

#check @TopComb.HW.unionCollar_subset_ge
/-- info: 'TopComb.HW.unionCollar_subset_ge' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.unionCollar_subset_ge

#check @TopComb.HW.eventually_weberLemma5_collar
/-- info: 'TopComb.HW.eventually_weberLemma5_collar' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.eventually_weberLemma5_collar

#check @TopComb.HW.face_subset_face_of_subset
/-- info: 'TopComb.HW.face_subset_face_of_subset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.face_subset_face_of_subset

#check @TopComb.HW.eventually_of_forall_le
/-- info: 'TopComb.HW.eventually_of_forall_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.eventually_of_forall_le

#check @TopComb.HW.notMem_facet_of_double
/-- info: 'TopComb.HW.notMem_facet_of_double' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.notMem_facet_of_double

#check @TopComb.HW.one_lt_of_farCond
/-- info: 'TopComb.HW.one_lt_of_farCond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.one_lt_of_farCond

#check @TopComb.HW.bary_notMem_face
/-- info: 'TopComb.HW.bary_notMem_face' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.bary_notMem_face

#check @TopComb.HW.TubeFrame.joinSet_base_ball_of_link
/-- info: 'TopComb.HW.TubeFrame.joinSet_base_ball_of_link' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.TubeFrame.joinSet_base_ball_of_link

#check @TopComb.HW.shell_of_projR
/-- info: 'TopComb.HW.shell_of_projR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.shell_of_projR

#check @TopComb.HW.mem_of_product
/-- info: 'TopComb.HW.mem_of_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.mem_of_product

#check @TopComb.HW.eventually_weberLemma5_prop7
/-- info: 'TopComb.HW.eventually_weberLemma5_prop7' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.eventually_weberLemma5_prop7

#check @TopComb.HW.exists_tgp_of_mem
/-- info: 'TopComb.HW.exists_tgp_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_tgp_of_mem

#check @TopComb.HW.weber_lemma6_prop7
/-- info: 'TopComb.HW.weber_lemma6_prop7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.weber_lemma6_prop7
