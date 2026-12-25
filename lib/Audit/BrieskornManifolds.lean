module

import TopComb.TransformationGroups.BrieskornManifolds.LevelSetCharts
import TopComb.TransformationGroups.BrieskornManifolds.SmoothStructure
import TopComb.TransformationGroups.BrieskornManifolds.CoordinateInvolution
import TopComb.TransformationGroups.BrieskornManifolds.NormalOrientation
import TopComb.TransformationGroups.BrieskornManifolds.Orientations
import TopComb.TransformationGroups.BrieskornManifolds.SimplyConnected
import TopComb.TransformationGroups.BrieskornManifolds.HomotopySphere
import TopComb.TransformationGroups.BrieskornManifolds.AdaptedCharts
import TopComb.TransformationGroups.BrieskornManifolds.PositiveCharts
import TopComb.TransformationGroups.BrieskornManifolds.CoordinateCharts
import TopComb.TransformationGroups.BrieskornManifolds.RotatingPageData
import TopComb.TransformationGroups.BrieskornManifolds.CoordinatePages

/-! # Axiom audit of the library: Brieskorn manifolds

Prints the results of `TopComb/TransformationGroups/BrieskornManifolds/`; checks that each depends
on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`):
the smooth structure and orientations of the Brieskorn manifolds, the change of the sign of a
coordinate, simple connectivity, homeomorphisms with spheres, charts at the fixed points, and the
rational cohomology of the pages of a coordinate with its monodromy and pairing.
Run with `lake env lean -DwarningAsError=true Audit/BrieskornManifolds.lean`. -/

#check TopComb.Manifold.mapModel
/-- info: 'TopComb.Manifold.mapModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Manifold.mapModel

#check TopComb.Manifold.isManifold_mapModel
/-- info: 'TopComb.Manifold.isManifold_mapModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Manifold.isManifold_mapModel

#check TopComb.Manifold.contMDiff_mapModel_left
/-- info: 'TopComb.Manifold.contMDiff_mapModel_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Manifold.contMDiff_mapModel_left

#check TopComb.Manifold.contMDiff_mapModel_right
/-- info: 'TopComb.Manifold.contMDiff_mapModel_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Manifold.contMDiff_mapModel_right

#check TopComb.Manifold.IsRegularLevel.euclideanCharts
/-- info: 'TopComb.Manifold.IsRegularLevel.euclideanCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Manifold.IsRegularLevel.euclideanCharts

#check TopComb.Manifold.IsRegularLevel.isManifold_euclideanCharts
/-- info: 'TopComb.Manifold.IsRegularLevel.isManifold_euclideanCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Manifold.IsRegularLevel.isManifold_euclideanCharts

#check TopComb.Manifold.IsRegularLevel.contMDiff_coe_euclideanCharts
/-- info: 'TopComb.Manifold.IsRegularLevel.contMDiff_coe_euclideanCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Manifold.IsRegularLevel.contMDiff_coe_euclideanCharts

#check TopComb.Manifold.IsRegularLevel.contMDiff_mk_euclideanCharts
/-- info: 'TopComb.Manifold.IsRegularLevel.contMDiff_mk_euclideanCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Manifold.IsRegularLevel.contMDiff_mk_euclideanCharts

#check TopComb.Manifold.IsRegularLevel.injective_and_mem_range_euclideanCharts
/-- info: 'TopComb.Manifold.IsRegularLevel.injective_and_mem_range_euclideanCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Manifold.IsRegularLevel.injective_and_mem_range_euclideanCharts

#check TopComb.Brieskorn.defFun
/-- info: 'TopComb.Brieskorn.defFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.defFun

#check TopComb.Brieskorn.brieskornSet_eq
/-- info: 'TopComb.Brieskorn.brieskornSet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.brieskornSet_eq

#check TopComb.Brieskorn.defDeriv
/-- info: 'TopComb.Brieskorn.defDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.defDeriv

#check TopComb.Brieskorn.defDeriv_fst
/-- info: 'TopComb.Brieskorn.defDeriv_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.defDeriv_fst

#check TopComb.Brieskorn.defDeriv_snd
/-- info: 'TopComb.Brieskorn.defDeriv_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.defDeriv_snd

#check TopComb.Brieskorn.hasFDerivAt_defFun
/-- info: 'TopComb.Brieskorn.hasFDerivAt_defFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.hasFDerivAt_defFun

#check TopComb.Brieskorn.contDiff_defFun
/-- info: 'TopComb.Brieskorn.contDiff_defFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.contDiff_defFun

#check TopComb.Brieskorn.surjective_defDeriv
/-- info: 'TopComb.Brieskorn.surjective_defDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.surjective_defDeriv

#check TopComb.Brieskorn.isRegularLevel_defFun
/-- info: 'TopComb.Brieskorn.isRegularLevel_defFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.isRegularLevel_defFun

#check TopComb.Brieskorn.finrank_sub_eq
/-- info: 'TopComb.Brieskorn.finrank_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.finrank_sub_eq

#check TopComb.Brieskorn.contMDiff_coe
/-- info: 'TopComb.Brieskorn.contMDiff_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.contMDiff_coe

#check TopComb.Brieskorn.contMDiff_iff
/-- info: 'TopComb.Brieskorn.contMDiff_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.contMDiff_iff

#check TopComb.Brieskorn.tangentIncl
/-- info: 'TopComb.Brieskorn.tangentIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.tangentIncl

#check TopComb.Brieskorn.injective_tangentIncl
/-- info: 'TopComb.Brieskorn.injective_tangentIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.injective_tangentIncl

#check TopComb.Brieskorn.exists_tangentIncl_eq_iff
/-- info: 'TopComb.Brieskorn.exists_tangentIncl_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.exists_tangentIncl_eq_iff

#check TopComb.Brieskorn.defDeriv_tangentIncl
/-- info: 'TopComb.Brieskorn.defDeriv_tangentIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.defDeriv_tangentIncl

#check TopComb.Brieskorn.coord
/-- info: 'TopComb.Brieskorn.coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.coord

#check TopComb.Brieskorn.signChange
/-- info: 'TopComb.Brieskorn.signChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.signChange

#check TopComb.Brieskorn.signChange_apply
/-- info: 'TopComb.Brieskorn.signChange_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.signChange_apply

#check TopComb.Brieskorn.coord_signChange
/-- info: 'TopComb.Brieskorn.coord_signChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.coord_signChange

#check TopComb.Brieskorn.signChange_signChange
/-- info: 'TopComb.Brieskorn.signChange_signChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.signChange_signChange

#check TopComb.Brieskorn.signChange_eq_iff
/-- info: 'TopComb.Brieskorn.signChange_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.signChange_eq_iff

#check TopComb.Brieskorn.contMDiff_coord
/-- info: 'TopComb.Brieskorn.contMDiff_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.contMDiff_coord

#check TopComb.Brieskorn.contMDiff_signChange
/-- info: 'TopComb.Brieskorn.contMDiff_signChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.contMDiff_signChange

#check TopComb.Brieskorn.mfderiv_coord
/-- info: 'TopComb.Brieskorn.mfderiv_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.mfderiv_coord

#check TopComb.Brieskorn.defDeriv_single
/-- info: 'TopComb.Brieskorn.defDeriv_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.defDeriv_single

#check TopComb.Brieskorn.surjective_mfderiv_coord
/-- info: 'TopComb.Brieskorn.surjective_mfderiv_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.surjective_mfderiv_coord

#check TopComb.Brieskorn.zeroSetHomeomorph
/-- info: 'TopComb.Brieskorn.zeroSetHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.zeroSetHomeomorph

#check TopComb.Brieskorn.connectedSpace_of_coprime
/-- info: 'TopComb.Brieskorn.connectedSpace_of_coprime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.connectedSpace_of_coprime

#check TopComb.Brieskorn.isConnected_fixed
/-- info: 'TopComb.Brieskorn.isConnected_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.isConnected_fixed

#check TopComb.gradients
/-- info: 'TopComb.gradients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradients

#check TopComb.inner_gradients
/-- info: 'TopComb.inner_gradients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_gradients

#check TopComb.continuous_gradients
/-- info: 'TopComb.continuous_gradients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_gradients

#check TopComb.linearIndependent_gradients
/-- info: 'TopComb.linearIndependent_gradients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearIndependent_gradients

#check TopComb.det_sumElim
/-- info: 'TopComb.det_sumElim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_sumElim

#check TopComb.nonempty_fixedOrientation_of_ker
/-- info: 'TopComb.nonempty_fixedOrientation_of_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_fixedOrientation_of_ker

#check TopComb.Brieskorn.coordMulL
/-- info: 'TopComb.Brieskorn.coordMulL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.coordMulL

#check TopComb.Brieskorn.coordMulL_apply
/-- info: 'TopComb.Brieskorn.coordMulL_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.coordMulL_apply

#check TopComb.Brieskorn.tangentIncl_mfderiv_signChange
/-- info: 'TopComb.Brieskorn.tangentIncl_mfderiv_signChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.tangentIncl_mfderiv_signChange

#check TopComb.Brieskorn.mfderiv_signChange_eq_iff
/-- info: 'TopComb.Brieskorn.mfderiv_signChange_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.mfderiv_signChange_eq_iff

#check TopComb.Brieskorn.continuous_defDeriv
/-- info: 'TopComb.Brieskorn.continuous_defDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.continuous_defDeriv

#check TopComb.Brieskorn.nonempty_orientation
/-- info: 'TopComb.Brieskorn.nonempty_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.nonempty_orientation

#check TopComb.Brieskorn.nonempty_fixedOrientation
/-- info: 'TopComb.Brieskorn.nonempty_fixedOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.nonempty_fixedOrientation

#check TopComb.Brieskorn.reindex
/-- info: 'TopComb.Brieskorn.reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.reindex

#check TopComb.Brieskorn.reindex_apply
/-- info: 'TopComb.Brieskorn.reindex_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.reindex_apply

#check TopComb.Brieskorn.sum_consTwo
/-- info: 'TopComb.Brieskorn.sum_consTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.sum_consTwo

#check TopComb.Brieskorn.norm_sq_fin
/-- info: 'TopComb.Brieskorn.norm_sq_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.norm_sq_fin

#check TopComb.Brieskorn.mem_consTwo_iff
/-- info: 'TopComb.Brieskorn.mem_consTwo_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.mem_consTwo_iff

#check TopComb.Brieskorn.gramBase
/-- info: 'TopComb.Brieskorn.gramBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.gramBase

#check TopComb.Brieskorn.baseFamily
/-- info: 'TopComb.Brieskorn.baseFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.baseFamily

#check TopComb.Brieskorn.contractibleSpace_gramBase
/-- info: 'TopComb.Brieskorn.contractibleSpace_gramBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.contractibleSpace_gramBase

#check TopComb.Brieskorn.isPreconnected_singular
/-- info: 'TopComb.Brieskorn.isPreconnected_singular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.isPreconnected_singular

#check TopComb.Brieskorn.lastCoords
/-- info: 'TopComb.Brieskorn.lastCoords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.lastCoords

#check TopComb.Brieskorn.pairGram_lastCoords
/-- info: 'TopComb.Brieskorn.pairGram_lastCoords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.pairGram_lastCoords

#check TopComb.Brieskorn.gramHomeomorphCons
/-- info: 'TopComb.Brieskorn.gramHomeomorphCons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.gramHomeomorphCons

#check TopComb.Brieskorn.simplyConnectedSpace_cons
/-- info: 'TopComb.Brieskorn.simplyConnectedSpace_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.simplyConnectedSpace_cons

#check TopComb.Brieskorn.simplyConnectedSpace
/-- info: 'TopComb.Brieskorn.simplyConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.simplyConnectedSpace

#check TopComb.Brieskorn.nonempty_homeomorph_sphere
/-- info: 'TopComb.Brieskorn.nonempty_homeomorph_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.nonempty_homeomorph_sphere

#check TopComb.Brieskorn.nonempty_homeomorph_sphere_of_odd
/-- info: 'TopComb.Brieskorn.nonempty_homeomorph_sphere_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.nonempty_homeomorph_sphere_of_odd

#check TopComb.lastPlane
/-- info: 'TopComb.lastPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lastPlane

#check TopComb.lastPlane_apply
/-- info: 'TopComb.lastPlane_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lastPlane_apply

#check TopComb.replacePlane
/-- info: 'TopComb.replacePlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.replacePlane

#check TopComb.replacePlane_castAdd
/-- info: 'TopComb.replacePlane_castAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.replacePlane_castAdd

#check TopComb.lastPlane_replacePlane
/-- info: 'TopComb.lastPlane_replacePlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lastPlane_replacePlane

#check TopComb.ext_lastPlane
/-- info: 'TopComb.ext_lastPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ext_lastPlane

#check TopComb.linInvolution_castAdd
/-- info: 'TopComb.linInvolution_castAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linInvolution_castAdd

#check TopComb.lastPlane_linInvolution
/-- info: 'TopComb.lastPlane_linInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lastPlane_linInvolution

#check TopComb.linInvolution_eq_iff_lastPlane
/-- info: 'TopComb.linInvolution_eq_iff_lastPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linInvolution_eq_iff_lastPlane

#check TopComb.lastPlane_stdFrame
/-- info: 'TopComb.lastPlane_stdFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lastPlane_stdFrame

#check TopComb.planeRadius
/-- info: 'TopComb.planeRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeRadius

#check TopComb.planeRadius_pos
/-- info: 'TopComb.planeRadius_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeRadius_pos

#check TopComb.ballParam_eq_planeRadius
/-- info: 'TopComb.ballParam_eq_planeRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballParam_eq_planeRadius

#check TopComb.mfderiv_apply_involution
/-- info: 'TopComb.mfderiv_apply_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_apply_involution

#check TopComb.exists_chart_lastPlane
/-- info: 'TopComb.exists_chart_lastPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_chart_lastPlane

#check TopComb.continuous_mfderiv_const
/-- info: 'TopComb.continuous_mfderiv_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_mfderiv_const

#check TopComb.positive_mfderiv_iff
/-- info: 'TopComb.positive_mfderiv_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.positive_mfderiv_iff

#check TopComb.fixedPositive_mfderiv_iff
/-- info: 'TopComb.fixedPositive_mfderiv_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPositive_mfderiv_iff

#check TopComb.isPositiveInvariantChart_of_point
/-- info: 'TopComb.isPositiveInvariantChart_of_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPositiveInvariantChart_of_point

#check TopComb.planeUnit
/-- info: 'TopComb.planeUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeUnit

#check TopComb.lastPlane_stdFrame_natAdd
/-- info: 'TopComb.lastPlane_stdFrame_natAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lastPlane_stdFrame_natAdd

#check TopComb.stdFrame_castAdd
/-- info: 'TopComb.stdFrame_castAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stdFrame_castAdd

#check TopComb.map_mem_span_range
/-- info: 'TopComb.map_mem_span_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_mem_span_range

#check TopComb.sameSide_of_plane
/-- info: 'TopComb.sameSide_of_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSide_of_plane

#check TopComb.differentiable_planeRadius
/-- info: 'TopComb.differentiable_planeRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.differentiable_planeRadius

#check TopComb.mfderiv_apply_mfderiv_chart
/-- info: 'TopComb.mfderiv_apply_mfderiv_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_apply_mfderiv_chart

#check TopComb.IsPlanePositive
/-- info: 'TopComb.IsPlanePositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPlanePositive

#check TopComb.isPlanePositive_iff
/-- info: 'TopComb.isPlanePositive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPlanePositive_iff

#check TopComb.exists_positive_chart_lastPlane
/-- info: 'TopComb.exists_positive_chart_lastPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_positive_chart_lastPlane

#check TopComb.Brieskorn.exists_positive_chart_coord
/-- info: 'TopComb.Brieskorn.exists_positive_chart_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.exists_positive_chart_coord

#check TopComb.bijective_coefficientMap
/-- info: 'TopComb.bijective_coefficientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_coefficientMap

#check TopComb.fieldCoeffIso
/-- info: 'TopComb.fieldCoeffIso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fieldCoeffIso

#check TopComb.fieldEquiv
/-- info: 'TopComb.fieldEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fieldEquiv

#check TopComb.fieldEquiv_apply
/-- info: 'TopComb.fieldEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fieldEquiv_apply

#check TopComb.fieldEquiv_naturality
/-- info: 'TopComb.fieldEquiv_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fieldEquiv_naturality

#check TopComb.fieldEquiv_restrict
/-- info: 'TopComb.fieldEquiv_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fieldEquiv_restrict

#check TopComb.fieldEquiv_cup
/-- info: 'TopComb.fieldEquiv_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fieldEquiv_cup

#check TopComb.unionConnecting_eq_zero
/-- info: 'TopComb.unionConnecting_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unionConnecting_eq_zero

#check TopComb.mvConnecting_cup_ne_zero
/-- info: 'TopComb.mvConnecting_cup_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mvConnecting_cup_ne_zero

#check TopComb.irreducible_of_conj
/-- info: 'TopComb.irreducible_of_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.irreducible_of_conj

#check TopComb.irreducible_of_inverse
/-- info: 'TopComb.irreducible_of_inverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.irreducible_of_inverse

#check TopComb.RotatingPhase.sector_eq
/-- info: 'TopComb.RotatingPhase.sector_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.sector_eq

#check TopComb.RotatingPhase.sector_singleton_eq
/-- info: 'TopComb.RotatingPhase.sector_singleton_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.sector_singleton_eq

#check TopComb.RotatingPhase.sector_circleArc_eq
/-- info: 'TopComb.RotatingPhase.sector_circleArc_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.sector_circleArc_eq

#check TopComb.RotatingPhase.isPhasedMap_rot
/-- info: 'TopComb.RotatingPhase.isPhasedMap_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.isPhasedMap_rot

#check TopComb.RotatingPhase.exp_two_pi
/-- info: 'TopComb.RotatingPhase.exp_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.exp_two_pi

#check TopComb.RotatingPhase.exp_neg_two_pi
/-- info: 'TopComb.RotatingPhase.exp_neg_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.exp_neg_two_pi

#check TopComb.RotatingPhase.rot_rot_neg
/-- info: 'TopComb.RotatingPhase.rot_rot_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.rot_rot_neg

#check TopComb.RotatingPhase.pageRotation
/-- info: 'TopComb.RotatingPhase.pageRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.pageRotation

#check TopComb.RotatingPhase.pageRotation_neg
/-- info: 'TopComb.RotatingPhase.pageRotation_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.pageRotation_neg

#check TopComb.RotatingPhase.bijective_restrictSector
/-- info: 'TopComb.RotatingPhase.bijective_restrictSector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.bijective_restrictSector

#check TopComb.RotatingPhase.pullClass_rot_restrict
/-- info: 'TopComb.RotatingPhase.pullClass_rot_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.pullClass_rot_restrict

#check TopComb.RotatingPhase.pageRotation_two_pi
/-- info: 'TopComb.RotatingPhase.pageRotation_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.pageRotation_two_pi

#check TopComb.RotatingPhase.pageRotation_restrict
/-- info: 'TopComb.RotatingPhase.pageRotation_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.pageRotation_restrict

#check TopComb.RotatingPhase.exists_pageData
/-- info: 'TopComb.RotatingPhase.exists_pageData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.exists_pageData

#check TopComb.RotatingPhase.exists_pairing_ne_zero
/-- info: 'TopComb.RotatingPhase.exists_pairing_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.exists_pairing_ne_zero

#check TopComb.RotatingPhase.pageRotation_irreducible
/-- info: 'TopComb.RotatingPhase.pageRotation_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotatingPhase.pageRotation_irreducible

#check TopComb.contDiff_planeRadius
/-- info: 'TopComb.contDiff_planeRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_planeRadius

#check TopComb.exists_positive_isAdaptedChart
/-- info: 'TopComb.exists_positive_isAdaptedChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_positive_isAdaptedChart

#check TopComb.Brieskorn.isDefiningFunction_coord
/-- info: 'TopComb.Brieskorn.isDefiningFunction_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.isDefiningFunction_coord

#check TopComb.Brieskorn.exists_isAdaptedChart_coord
/-- info: 'TopComb.Brieskorn.exists_isAdaptedChart_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.exists_isAdaptedChart_coord

#check TopComb.Brieskorn.pageMonodromy
/-- info: 'TopComb.Brieskorn.pageMonodromy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.pageMonodromy

#check TopComb.Brieskorn.pageData_three_five
/-- info: 'TopComb.Brieskorn.pageData_three_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.pageData_three_five

#check TopComb.Brieskorn.pageData_three
/-- info: 'TopComb.Brieskorn.pageData_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Brieskorn.pageData_three
