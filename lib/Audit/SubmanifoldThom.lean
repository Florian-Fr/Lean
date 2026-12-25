module

import TopComb.Index.SubmanifoldThom.TubeCap
import TopComb.Index.SubmanifoldThom.OrthogonalDisc

/-! The Thom class of a smooth oriented submanifold, its cap product with fundamental classes, and
small discs orthogonal to a submanifold. -/

-- TopComb.Index.SubmanifoldThom.OpenSupport

#check @TopComb.SubmanifoldThom.sectionPairMap
/--
info: 'TopComb.SubmanifoldThom.sectionPairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.sectionPairMap

#check @TopComb.SubmanifoldThom.compl_image_subset
/--
info: 'TopComb.SubmanifoldThom.compl_image_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.compl_image_subset

#check @TopComb.SubmanifoldThom.trackSet
/--
info: 'TopComb.SubmanifoldThom.trackSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.trackSet

#check @TopComb.SubmanifoldThom.isOpen_trackSet
/--
info: 'TopComb.SubmanifoldThom.isOpen_trackSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.isOpen_trackSet

#check @TopComb.SubmanifoldThom.capOnSupport_eq_section
/--
info: 'TopComb.SubmanifoldThom.capOnSupport_eq_section' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.capOnSupport_eq_section

#check @TopComb.SubmanifoldThom.capOnSupport_fundamentalClassOn
/--
info: 'TopComb.SubmanifoldThom.capOnSupport_fundamentalClassOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.capOnSupport_fundamentalClassOn

-- TopComb.Index.SubmanifoldThom.AdaptedChart

#check @TopComb.SubmanifoldThom.AdaptedChart
/--
info: 'TopComb.SubmanifoldThom.AdaptedChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.AdaptedChart

#check @TopComb.SubmanifoldThom.pointClass_eq_zsmul
/--
info: 'TopComb.SubmanifoldThom.pointClass_eq_zsmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.pointClass_eq_zsmul

#check @TopComb.SubmanifoldThom.kronecker_comap_of_eq
/--
info: 'TopComb.SubmanifoldThom.kronecker_comap_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.kronecker_comap_of_eq

#check @TopComb.SubmanifoldThom.AdaptedChart.mapsTo_off
/--
info: 'TopComb.SubmanifoldThom.AdaptedChart.mapsTo_off' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.AdaptedChart.mapsTo_off

#check @TopComb.SubmanifoldThom.AdaptedChart.fibre
/--
info: 'TopComb.SubmanifoldThom.AdaptedChart.fibre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.AdaptedChart.fibre

#check @TopComb.SubmanifoldThom.AdaptedChart.value
/--
info: 'TopComb.SubmanifoldThom.AdaptedChart.value' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.AdaptedChart.value

#check @TopComb.SubmanifoldThom.AdaptedChart.fibre_eq
/--
info: 'TopComb.SubmanifoldThom.AdaptedChart.fibre_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.AdaptedChart.fibre_eq

#check @TopComb.SubmanifoldThom.modelSection
/--
info: 'TopComb.SubmanifoldThom.modelSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.modelSection

#check @TopComb.SubmanifoldThom.modelProjection
/--
info: 'TopComb.SubmanifoldThom.modelProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.modelProjection

#check @TopComb.SubmanifoldThom.model_leftInverse
/--
info: 'TopComb.SubmanifoldThom.model_leftInverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.model_leftInverse

#check @TopComb.SubmanifoldThom.range_modelSection
/--
info: 'TopComb.SubmanifoldThom.range_modelSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.range_modelSection

#check @TopComb.SubmanifoldThom.modelContraction
/--
info: 'TopComb.SubmanifoldThom.modelContraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.modelContraction

#check @TopComb.SubmanifoldThom.mapsTo_modelSection_compl
/--
info: 'TopComb.SubmanifoldThom.mapsTo_modelSection_compl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.mapsTo_modelSection_compl

#check @TopComb.SubmanifoldThom.modelClass
/--
info: 'TopComb.SubmanifoldThom.modelClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.modelClass

#check @TopComb.SubmanifoldThom.exists_cupOriented_model
/--
info: 'TopComb.SubmanifoldThom.exists_cupOriented_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.exists_cupOriented_model

#check @TopComb.SubmanifoldThom.cupOriented_model
/--
info: 'TopComb.SubmanifoldThom.cupOriented_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.cupOriented_model

#check @TopComb.SubmanifoldThom.retractPointCapProj_model
/--
info: 'TopComb.SubmanifoldThom.retractPointCapProj_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.retractPointCapProj_model

-- TopComb.Index.SubmanifoldThom.PointCap

#check @TopComb.SubmanifoldThom.capOnSupport_zsmul
/--
info: 'TopComb.SubmanifoldThom.capOnSupport_zsmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.capOnSupport_zsmul

#check @TopComb.SubmanifoldThom.localHomologyMap_fundamentalClassOn_of_eq
/--
info: 'TopComb.SubmanifoldThom.localHomologyMap_fundamentalClassOn_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.localHomologyMap_fundamentalClassOn_of_eq

#check @TopComb.SubmanifoldThom.AdaptedChart.mapsTo_range_compl
/--
info: 'TopComb.SubmanifoldThom.AdaptedChart.mapsTo_range_compl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.AdaptedChart.mapsTo_range_compl

#check @TopComb.SubmanifoldThom.AdaptedChart.pullback_eq
/--
info: 'TopComb.SubmanifoldThom.AdaptedChart.pullback_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.AdaptedChart.pullback_eq

#check @TopComb.SubmanifoldThom.AdaptedChart.capOnSupport_point
/--
info: 'TopComb.SubmanifoldThom.AdaptedChart.capOnSupport_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.AdaptedChart.capOnSupport_point

-- TopComb.Index.SubmanifoldThom.ChartValue

#check @TopComb.SubmanifoldThom.exists_isOpenEmbedding_ball
/--
info: 'TopComb.SubmanifoldThom.exists_isOpenEmbedding_ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.exists_isOpenEmbedding_ball

#check @TopComb.SubmanifoldThom.cupOriented_comap_model
/--
info: 'TopComb.SubmanifoldThom.cupOriented_comap_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.cupOriented_comap_model

#check @TopComb.SubmanifoldThom.modelChart
/--
info: 'TopComb.SubmanifoldThom.modelChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.modelChart

#check @TopComb.SubmanifoldThom.value_modelChart
/--
info: 'TopComb.SubmanifoldThom.value_modelChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.value_modelChart

#check @TopComb.SubmanifoldThom.normalCoordinate
/--
info: 'TopComb.SubmanifoldThom.normalCoordinate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.normalCoordinate

#check @TopComb.SubmanifoldThom.mapsTo_normalCoordinate
/--
info: 'TopComb.SubmanifoldThom.mapsTo_normalCoordinate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.mapsTo_normalCoordinate

#check @TopComb.SubmanifoldThom.value_modelClass_eq
/--
info: 'TopComb.SubmanifoldThom.value_modelClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.value_modelClass_eq

#check @TopComb.SubmanifoldThom.value_modelClass
/--
info: 'TopComb.SubmanifoldThom.value_modelClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.value_modelClass

#check @TopComb.SubmanifoldThom.AdaptedChart.exists_shrink
/--
info: 'TopComb.SubmanifoldThom.AdaptedChart.exists_shrink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.AdaptedChart.exists_shrink

#check @TopComb.SubmanifoldThom.AdaptedChart.exists_factor
/--
info: 'TopComb.SubmanifoldThom.AdaptedChart.exists_factor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.AdaptedChart.exists_factor

#check @TopComb.SubmanifoldThom.AdaptedChart.value_shrink
/--
info: 'TopComb.SubmanifoldThom.AdaptedChart.value_shrink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.AdaptedChart.value_shrink

#check @TopComb.SubmanifoldThom.AdaptedChart.value_eq
/--
info: 'TopComb.SubmanifoldThom.AdaptedChart.value_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.AdaptedChart.value_eq

#check @TopComb.SubmanifoldThom.AdaptedChart.generator_eq
/--
info: 'TopComb.SubmanifoldThom.AdaptedChart.generator_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.AdaptedChart.generator_eq

-- TopComb.Index.SubmanifoldThom.ThomClass

#check @TopComb.SubmanifoldThom.cupOriented_neg
/--
info: 'TopComb.SubmanifoldThom.cupOriented_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.cupOriented_neg

#check @TopComb.SubmanifoldThom.exists_adaptedChart
/--
info: 'TopComb.SubmanifoldThom.exists_adaptedChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.exists_adaptedChart

#check @TopComb.SubmanifoldThom.AdaptedChart.exists_recentre
/--
info: 'TopComb.SubmanifoldThom.AdaptedChart.exists_recentre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.AdaptedChart.exists_recentre

#check @TopComb.SubmanifoldThom.IsThomClass
/--
info: 'TopComb.SubmanifoldThom.IsThomClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.IsThomClass

#check @TopComb.SubmanifoldThom.IsThomClass.comap
/--
info: 'TopComb.SubmanifoldThom.IsThomClass.comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.IsThomClass.comap

#check @TopComb.SubmanifoldThom.restrictInclusion
/--
info: 'TopComb.SubmanifoldThom.restrictInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.restrictInclusion

#check @TopComb.SubmanifoldThom.IsThomClass.restrict
/--
info: 'TopComb.SubmanifoldThom.IsThomClass.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.IsThomClass.restrict

#check @TopComb.SubmanifoldThom.AdaptedChart.fibre_eq_of_value
/--
info: 'TopComb.SubmanifoldThom.AdaptedChart.fibre_eq_of_value' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.AdaptedChart.fibre_eq_of_value

#check @TopComb.SubmanifoldThom.AdaptedChart.value_of_fibre_eq
/--
info: 'TopComb.SubmanifoldThom.AdaptedChart.value_of_fibre_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.AdaptedChart.value_of_fibre_eq

#check @TopComb.SubmanifoldThom.IsTube
/--
info: 'TopComb.SubmanifoldThom.IsTube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.IsTube

#check @TopComb.SubmanifoldThom.IsTube.mapsTo
/--
info: 'TopComb.SubmanifoldThom.IsTube.mapsTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.IsTube.mapsTo

#check @TopComb.SubmanifoldThom.IsTube.pairMap
/--
info: 'TopComb.SubmanifoldThom.IsTube.pairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.IsTube.pairMap

#check @TopComb.SubmanifoldThom.IsTube.isIso_singularCohomologyMap
/--
info: 'TopComb.SubmanifoldThom.IsTube.isIso_singularCohomologyMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.IsTube.isIso_singularCohomologyMap

#check @TopComb.SubmanifoldThom.IsTube.injective
/--
info: 'TopComb.SubmanifoldThom.IsTube.injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.IsTube.injective

#check @TopComb.SubmanifoldThom.IsTube.fibre_eq
/--
info: 'TopComb.SubmanifoldThom.IsTube.fibre_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.IsTube.fibre_eq

#check @TopComb.SubmanifoldThom.IsTube.exists_chart
/--
info: 'TopComb.SubmanifoldThom.IsTube.exists_chart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.IsTube.exists_chart

#check @TopComb.SubmanifoldThom.IsTube.generator_compatible
/--
info: 'TopComb.SubmanifoldThom.IsTube.generator_compatible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.IsTube.generator_compatible

#check @TopComb.SubmanifoldThom.IsTube.eq_of_isThomClass
/--
info: 'TopComb.SubmanifoldThom.IsTube.eq_of_isThomClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.IsTube.eq_of_isThomClass

#check @TopComb.SubmanifoldThom.IsTube.exists_isThomClass
/--
info: 'TopComb.SubmanifoldThom.IsTube.exists_isThomClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.IsTube.exists_isThomClass

-- TopComb.Index.SubmanifoldThom.TubeCap

#check @TopComb.SubmanifoldThom.retractPointCapProj_of_isThomClass
/--
info: 'TopComb.SubmanifoldThom.retractPointCapProj_of_isThomClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.retractPointCapProj_of_isThomClass

#check @TopComb.SubmanifoldThom.IsTube.capOnSupport_fundamentalClassOn
/--
info: 'TopComb.SubmanifoldThom.IsTube.capOnSupport_fundamentalClassOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.IsTube.capOnSupport_fundamentalClassOn

#check @TopComb.SubmanifoldThom.inclusion
/--
info: 'TopComb.SubmanifoldThom.inclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.inclusion

#check @TopComb.SubmanifoldThom.exists_isTube
/--
info: 'TopComb.SubmanifoldThom.exists_isTube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.exists_isTube

#check @TopComb.SubmanifoldThom.existsUnique_isThomClass
/--
info: 'TopComb.SubmanifoldThom.existsUnique_isThomClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.existsUnique_isThomClass

#check @TopComb.SubmanifoldThom.IsThomClass.capOnSupport_fundamentalClassOn
/--
info: 'TopComb.SubmanifoldThom.IsThomClass.capOnSupport_fundamentalClassOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.IsThomClass.capOnSupport_fundamentalClassOn

-- TopComb.Index.SubmanifoldThom.OrthogonalDisc

#check @TopComb.SubmanifoldThom.IsDisc
/--
info: 'TopComb.SubmanifoldThom.IsDisc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.IsDisc

#check @TopComb.SubmanifoldThom.exists_nhds_eq_zero
/--
info: 'TopComb.SubmanifoldThom.exists_nhds_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.exists_nhds_eq_zero

#check @TopComb.SubmanifoldThom.exists_isDisc
/--
info: 'TopComb.SubmanifoldThom.exists_isDisc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.exists_isDisc

#check @TopComb.SubmanifoldThom.exists_orthogonal_disc
/--
info: 'TopComb.SubmanifoldThom.exists_orthogonal_disc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubmanifoldThom.exists_orthogonal_disc
