module

import TopComb.CechBorel.DualityBases
import TopComb.CechBorel.DualityBundlePairs
import TopComb.CechBorel.DualityCellStep
import TopComb.CechBorel.DualityCellular
import TopComb.CechBorel.DualityClassification
import TopComb.CechBorel.DualityComponents
import TopComb.CechBorel.DualityConvex
import TopComb.CechBorel.DualityCoordinates
import TopComb.CechBorel.DualityDegrees
import TopComb.CechBorel.DualityEvaluation
import TopComb.CechBorel.DualityFibre
import TopComb.CechBorel.DualityFixed
import TopComb.CechBorel.DualityGysin
import TopComb.CechBorel.DualityInvolution
import TopComb.CechBorel.DualityLemma
import TopComb.CechBorel.DualityLerayHirsch
import TopComb.CechBorel.DualityModels
import TopComb.CechBorel.DualityNonhomologous
import TopComb.CechBorel.DualityPairs
import TopComb.CechBorel.DualityProducts
import TopComb.CechBorel.DualityRanks
import TopComb.CechBorel.DualitySocle
import TopComb.CechBorel.DualitySpheres
import TopComb.CechBorel.DualityTheorem
import TopComb.CechBorel.DualityTotal

/-! # Axiom audit of the library: Poincaré duality pairs and their fixed point sets

Prints the statements on Poincaré duality pairs in Čech cohomology, on the fixed point sets of
actions on them, on involutions on cohomology products of two spheres, and on the Leray–Hirsch
theorem for fibre bundle pairs over finite CW complexes, used for Sections 1, 6 and 8 of Chapter
VII of Bredon's *Introduction to Compact Transformation Groups*, and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run
with `lake env lean -DwarningAsError=true Audit/CechBorelDuality.lean`. -/

#check TopComb.degreePart_sum_homogeneous
/-- info: 'TopComb.degreePart_sum_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreePart_sum_homogeneous

#check TopComb.coeff_eq_zero_of_ne
/-- info: 'TopComb.coeff_eq_zero_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coeff_eq_zero_of_ne

#check TopComb.finrank_of_homogeneous_basis
/-- info: 'TopComb.finrank_of_homogeneous_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_of_homogeneous_basis

#check TopComb.mem_of_homogeneous_basis
/-- info: 'TopComb.mem_of_homogeneous_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_of_homogeneous_basis

#check TopComb.bijective_of_homogeneous
/-- info: 'TopComb.bijective_of_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_of_homogeneous

#check TopComb.exists_eq_ite_of_sum_eq_one
/-- info: 'TopComb.exists_eq_ite_of_sum_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_ite_of_sum_eq_one

#check TopComb.exists_eq_add_ite
/-- info: 'TopComb.exists_eq_add_ite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_add_ite

#check TopComb.Cech.IsCohomologySphereProduct
/-- info: 'TopComb.Cech.IsCohomologySphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCohomologySphereProduct

#check TopComb.Cech.mem_of_sphereProduct_basis
/-- info: 'TopComb.Cech.mem_of_sphereProduct_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_of_sphereProduct_basis

#check TopComb.Cech.IsCohomologyProjectiveSum
/-- info: 'TopComb.Cech.IsCohomologyProjectiveSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCohomologyProjectiveSum

#check TopComb.paracompactSpace_of_finite_cover
/-- info: 'TopComb.paracompactSpace_of_finite_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.paracompactSpace_of_finite_cover

#check TopComb.Cech.IsFiberBundlePair
/-- info: 'TopComb.Cech.IsFiberBundlePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsFiberBundlePair

#check TopComb.Cech.IsFiberBundlePair.continuous
/-- info: 'TopComb.Cech.IsFiberBundlePair.continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsFiberBundlePair.continuous

#check TopComb.Cech.IsFiberBundlePair.isClosed
/-- info: 'TopComb.Cech.IsFiberBundlePair.isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsFiberBundlePair.isClosed

#check TopComb.Cech.IsFiberBundlePair.t2Space
/-- info: 'TopComb.Cech.IsFiberBundlePair.t2Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsFiberBundlePair.t2Space

#check TopComb.Cech.IsFiberBundlePair.paracompactSpace
/-- info: 'TopComb.Cech.IsFiberBundlePair.paracompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsFiberBundlePair.paracompactSpace

#check TopComb.Cech.chartMap
/-- info: 'TopComb.Cech.chartMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.chartMap

#check TopComb.Cech.proj_chartMap
/-- info: 'TopComb.Cech.proj_chartMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.proj_chartMap

#check TopComb.Cech.chartMap_mem_source
/-- info: 'TopComb.Cech.chartMap_mem_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.chartMap_mem_source

#check TopComb.Cech.apply_chartMap
/-- info: 'TopComb.Cech.apply_chartMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.apply_chartMap

#check TopComb.Cech.range_chartMap
/-- info: 'TopComb.Cech.range_chartMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_chartMap

#check TopComb.Cech.preimage_chartMap
/-- info: 'TopComb.Cech.preimage_chartMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_chartMap

#check TopComb.Cech.continuous_chartMap
/-- info: 'TopComb.Cech.continuous_chartMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_chartMap

#check TopComb.Cech.isClosedMap_chartMap
/-- info: 'TopComb.Cech.isClosedMap_chartMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosedMap_chartMap

#check TopComb.Cech.chartExtension
/-- info: 'TopComb.Cech.chartExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.chartExtension

#check TopComb.Cech.bundleFibreRestrict
/-- info: 'TopComb.Cech.bundleFibreRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bundleFibreRestrict

#check TopComb.Cech.bijective_fibreRestrict_chartExtension
/-- info: 'TopComb.Cech.bijective_fibreRestrict_chartExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_fibreRestrict_chartExtension

#check TopComb.Cech.isLerayHirschIn_of_chart
/-- info: 'TopComb.Cech.isLerayHirschIn_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isLerayHirschIn_of_chart

#check TopComb.Cech.cubeFaces
/-- info: 'TopComb.Cech.cubeFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cubeFaces

#check TopComb.Cech.mem_cubeFaces
/-- info: 'TopComb.Cech.mem_cubeFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_cubeFaces

#check TopComb.Cech.isClosed_convex_of_mem_cubeFaces
/-- info: 'TopComb.Cech.isClosed_convex_of_mem_cubeFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_convex_of_mem_cubeFaces

#check TopComb.Cech.mem_sphere_iff_cubeFaces
/-- info: 'TopComb.Cech.mem_sphere_iff_cubeFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_sphere_iff_cubeFaces

#check TopComb.Cech.exists_convex_cover
/-- info: 'TopComb.Cech.exists_convex_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_convex_cover

#check TopComb.Cech.IsLerayHirsch.of_convex_piece
/-- info: 'TopComb.Cech.IsLerayHirsch.of_convex_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLerayHirsch.of_convex_piece

#check TopComb.Cech.IsLerayHirsch.of_cell
/-- info: 'TopComb.Cech.IsLerayHirsch.of_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLerayHirsch.of_cell

#check TopComb.Cech.compactSpace_of_cwComplex
/-- info: 'TopComb.Cech.compactSpace_of_cwComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.compactSpace_of_cwComplex

#check TopComb.Cech.isLerayHirsch_empty_of_cwComplex
/-- info: 'TopComb.Cech.isLerayHirsch_empty_of_cwComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isLerayHirsch_empty_of_cwComplex

#check TopComb.Cech.relAction
/-- info: 'TopComb.Cech.relAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relAction

#check TopComb.Cech.relAction_lof
/-- info: 'TopComb.Cech.relAction_lof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relAction_lof

#check TopComb.Cech.relAction_mul
/-- info: 'TopComb.Cech.relAction_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relAction_mul

#check TopComb.Cech.relAction_one
/-- info: 'TopComb.Cech.relAction_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relAction_one

#check TopComb.Cech.absLhMap_tmul
/-- info: 'TopComb.Cech.absLhMap_tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.absLhMap_tmul

#check TopComb.Cech.absLhMap_mul_tmul
/-- info: 'TopComb.Cech.absLhMap_mul_tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.absLhMap_mul_tmul

#check TopComb.Cech.absLhMap_smul
/-- info: 'TopComb.Cech.absLhMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.absLhMap_smul

#check TopComb.Cech.IsCohomologyExtension
/-- info: 'TopComb.Cech.IsCohomologyExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCohomologyExtension

#check TopComb.Cech.bijective_absLhMap_of_cwComplex
/-- info: 'TopComb.Cech.bijective_absLhMap_of_cwComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_absLhMap_of_cwComplex

#check TopComb.Cech.sndMap
/-- info: 'TopComb.Cech.sndMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sndMap

#check TopComb.Cech.crossMap
/-- info: 'TopComb.Cech.crossMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.crossMap

#check TopComb.Cech.bijective_fibreRestrict_sndMap
/-- info: 'TopComb.Cech.bijective_fibreRestrict_sndMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_fibreRestrict_sndMap

#check TopComb.Cech.isFiberBundlePair_prod
/-- info: 'TopComb.Cech.isFiberBundlePair_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isFiberBundlePair_prod

#check TopComb.Cech.bijective_crossMap_of_cwComplex
/-- info: 'TopComb.Cech.bijective_crossMap_of_cwComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_crossMap_of_cwComplex

#check TopComb.exists_dimensions_three
/-- info: 'TopComb.exists_dimensions_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_dimensions_three

#check TopComb.exists_dimensions_four
/-- info: 'TopComb.exists_dimensions_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_dimensions_four

#check TopComb.eq_zero_of_sum_sphere_product
/-- info: 'TopComb.eq_zero_of_sum_sphere_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_sum_sphere_product

#check TopComb.eq_zero_of_sum_projective_sum
/-- info: 'TopComb.eq_zero_of_sum_projective_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_sum_projective_sum

#check TopComb.eq_zero_of_sum_pow
/-- info: 'TopComb.eq_zero_of_sum_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_sum_pow

#check TopComb.Cech.cohomologyRing_two_mul_comm
/-- info: 'TopComb.Cech.cohomologyRing_two_mul_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyRing_two_mul_comm

#check TopComb.Cech.exists_isModCohomologySphere
/-- info: 'TopComb.Cech.exists_isModCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isModCohomologySphere

#check TopComb.Cech.IsPoincareDualityPair.of_exists_mul_ne_zero
/-- info: 'TopComb.Cech.IsPoincareDualityPair.of_exists_mul_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsPoincareDualityPair.of_exists_mul_ne_zero

#check TopComb.Cech.of_mul_of_eq_zero
/-- info: 'TopComb.Cech.of_mul_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.of_mul_of_eq_zero

#check TopComb.Cech.isCohomologyProjectiveSpace_of_finrank_three
/-- info: 'TopComb.Cech.isCohomologyProjectiveSpace_of_finrank_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isCohomologyProjectiveSpace_of_finrank_three

#check TopComb.Cech.classification_of_finrank_four
/-- info: 'TopComb.Cech.classification_of_finrank_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.classification_of_finrank_four

#check TopComb.Cech.indicatorClass
/-- info: 'TopComb.Cech.indicatorClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.indicatorClass

#check TopComb.Cech.injective_indicatorClass
/-- info: 'TopComb.Cech.injective_indicatorClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_indicatorClass

#check TopComb.Cech.isClopen_connectedComponent_of_finite
/-- info: 'TopComb.Cech.isClopen_connectedComponent_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClopen_connectedComponent_of_finite

#check TopComb.Cech.exists_isPoincareDualityPair_of_socle
/-- info: 'TopComb.Cech.exists_isPoincareDualityPair_of_socle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isPoincareDualityPair_of_socle

#check TopComb.Cech.restrictBase
/-- info: 'TopComb.Cech.restrictBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrictBase

#check TopComb.Cech.bijective_fibreRestrict_restrictBase
/-- info: 'TopComb.Cech.bijective_fibreRestrict_restrictBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_fibreRestrict_restrictBase

#check TopComb.Cech.isLerayHirschIn_of_isClosed
/-- info: 'TopComb.Cech.isLerayHirschIn_of_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isLerayHirschIn_of_isClosed

#check TopComb.Cech.isLerayHirsch_preimage_of_convex
/-- info: 'TopComb.Cech.isLerayHirsch_preimage_of_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isLerayHirsch_preimage_of_convex

#check TopComb.Cech.isLerayHirsch_empty_of_convex_cover
/-- info: 'TopComb.Cech.isLerayHirsch_empty_of_convex_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isLerayHirsch_empty_of_convex_cover

#check TopComb.CechBorel.wAct
/-- info: 'TopComb.CechBorel.wAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.wAct

#check TopComb.CechBorel.wAct_eq
/-- info: 'TopComb.CechBorel.wAct_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.wAct_eq

#check TopComb.CechBorel.wAct_self
/-- info: 'TopComb.CechBorel.wAct_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.wAct_self

#check TopComb.CechBorel.wSign
/-- info: 'TopComb.CechBorel.wSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.wSign

#check TopComb.CechBorel.wSign_eq_one
/-- info: 'TopComb.CechBorel.wSign_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.wSign_eq_one

#check TopComb.CechBorel.act_wAct
/-- info: 'TopComb.CechBorel.act_wAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.act_wAct

#check TopComb.CechBorel.pairCup_wAct_left
/-- info: 'TopComb.CechBorel.pairCup_wAct_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pairCup_wAct_left

#check TopComb.CechBorel.pairCup_wAct_right
/-- info: 'TopComb.CechBorel.pairCup_wAct_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pairCup_wAct_right

#check TopComb.CechBorel.exists_section
/-- info: 'TopComb.CechBorel.exists_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_section

#check TopComb.CechBorel.toCech_act_succ
/-- info: 'TopComb.CechBorel.toCech_act_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCech_act_succ

#check TopComb.CechBorel.toCech_wAct
/-- info: 'TopComb.CechBorel.toCech_wAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCech_wAct

#check TopComb.CechBorel.coordEquiv
/-- info: 'TopComb.CechBorel.coordEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coordEquiv

#check TopComb.CechBorel.coordEquiv_apply
/-- info: 'TopComb.CechBorel.coordEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coordEquiv_apply

#check TopComb.CechBorel.coord
/-- info: 'TopComb.CechBorel.coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coord

#check TopComb.CechBorel.sum_wAct_coord
/-- info: 'TopComb.CechBorel.sum_wAct_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sum_wAct_coord

#check TopComb.CechBorel.coord_wAct_lift
/-- info: 'TopComb.CechBorel.coord_wAct_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coord_wAct_lift

#check TopComb.CechBorel.coord_self
/-- info: 'TopComb.CechBorel.coord_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coord_self

#check TopComb.CechBorel.coord_wAct_of_lt
/-- info: 'TopComb.CechBorel.coord_wAct_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coord_wAct_of_lt

#check TopComb.CechBorel.coord_wAct
/-- info: 'TopComb.CechBorel.coord_wAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coord_wAct

#check TopComb.CechBorel.coord_act
/-- info: 'TopComb.CechBorel.coord_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coord_act

#check TopComb.CechBorel.exists_last_coord
/-- info: 'TopComb.CechBorel.exists_last_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_last_coord

#check TopComb.CechBorel.exists_coord_pairCup_ne_zero
/-- info: 'TopComb.CechBorel.exists_coord_pairCup_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_coord_pairCup_ne_zero

#check TopComb.CechBorel.exists_pairCup_ne_zero
/-- info: 'TopComb.CechBorel.exists_pairCup_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_pairCup_ne_zero

#check TopComb.CechBorel.partMap
/-- info: 'TopComb.CechBorel.partMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.partMap

#check TopComb.CechBorel.subsingleton_of_low_degrees
/-- info: 'TopComb.CechBorel.subsingleton_of_low_degrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.subsingleton_of_low_degrees

#check TopComb.CechBorel.ext_partMap
/-- info: 'TopComb.CechBorel.ext_partMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.ext_partMap

#check TopComb.CechBorel.false_of_low_degrees
/-- info: 'TopComb.CechBorel.false_of_low_degrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.false_of_low_degrees

#check TopComb.CechBorel.mem_of_lifts
/-- info: 'TopComb.CechBorel.mem_of_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.mem_of_lifts

#check TopComb.CechBorel.mem_evenPart_two
/-- info: 'TopComb.CechBorel.mem_evenPart_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.mem_evenPart_two

#check TopComb.CechBorel.sum_of_apply
/-- info: 'TopComb.CechBorel.sum_of_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sum_of_apply

#check TopComb.CechBorel.dehomogenize_apply_of_lt
/-- info: 'TopComb.CechBorel.dehomogenize_apply_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize_apply_of_lt

#check TopComb.CechBorel.dehomogenize_apply_self
/-- info: 'TopComb.CechBorel.dehomogenize_apply_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize_apply_self

#check TopComb.CechBorel.fixedEval
/-- info: 'TopComb.CechBorel.fixedEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedEval

#check TopComb.CechBorel.fixedEval_mul
/-- info: 'TopComb.CechBorel.fixedEval_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedEval_mul

#check TopComb.CechBorel.fixedEval_one
/-- info: 'TopComb.CechBorel.fixedEval_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedEval_one

#check TopComb.CechBorel.fixedEval_wAct
/-- info: 'TopComb.CechBorel.fixedEval_wAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedEval_wAct

#check TopComb.CechBorel.fixedEval_of
/-- info: 'TopComb.CechBorel.fixedEval_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedEval_of

#check TopComb.CechBorel.fixedEval_apply_of_lt
/-- info: 'TopComb.CechBorel.fixedEval_apply_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedEval_apply_of_lt

#check TopComb.CechBorel.fixedEval_apply_self
/-- info: 'TopComb.CechBorel.fixedEval_apply_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedEval_apply_self

#check TopComb.CechBorel.exists_fixedEval_eq
/-- info: 'TopComb.CechBorel.exists_fixedEval_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_fixedEval_eq

#check TopComb.CechBorel.injective_fixedEval
/-- info: 'TopComb.CechBorel.injective_fixedEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.injective_fixedEval

#check TopComb.Cech.relCup
/-- info: 'TopComb.Cech.relCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relCup

#check TopComb.Cech.relCup_comm
/-- info: 'TopComb.Cech.relCup_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relCup_comm

#check TopComb.Cech.bijective_smul_one
/-- info: 'TopComb.Cech.bijective_smul_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_smul_one

#check TopComb.Cech.absLhMap
/-- info: 'TopComb.Cech.absLhMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.absLhMap

#check TopComb.Cech.absLhMap_lof
/-- info: 'TopComb.Cech.absLhMap_lof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.absLhMap_lof

#check TopComb.Cech.lhMap_empty
/-- info: 'TopComb.Cech.lhMap_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lhMap_empty

#check TopComb.Cech.bijective_totalRestrict
/-- info: 'TopComb.Cech.bijective_totalRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_totalRestrict

#check TopComb.Cech.isLerayHirsch_empty_iff
/-- info: 'TopComb.Cech.isLerayHirsch_empty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isLerayHirsch_empty_iff

#check TopComb.Cech.fibreRestrict
/-- info: 'TopComb.Cech.fibreRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fibreRestrict

#check TopComb.Cech.exists_bijective_fibreRestrict
/-- info: 'TopComb.Cech.exists_bijective_fibreRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_bijective_fibreRestrict

#check TopComb.Cech.bijective_lof_one
/-- info: 'TopComb.Cech.bijective_lof_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_lof_one

#check TopComb.Cech.isLerayHirsch_empty_of_contractibleSpace
/-- info: 'TopComb.Cech.isLerayHirsch_empty_of_contractibleSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isLerayHirsch_empty_of_contractibleSpace

#check TopComb.CechBorel.exists_smul_of_socle
/-- info: 'TopComb.CechBorel.exists_smul_of_socle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_smul_of_socle

#check TopComb.CechBorel.socle_eq_zero_of_ne
/-- info: 'TopComb.CechBorel.socle_eq_zero_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.socle_eq_zero_of_ne

#check TopComb.CechBorel.socle_eq_smul
/-- info: 'TopComb.CechBorel.socle_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.socle_eq_smul

#check TopComb.CechBorel.even_sub_of_socle
/-- info: 'TopComb.CechBorel.even_sub_of_socle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.even_sub_of_socle

#check TopComb.CechBorel.exists_product_ne_zero
/-- info: 'TopComb.CechBorel.exists_product_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_product_ne_zero

#check TopComb.CechBorel.surjective_relMap_top
/-- info: 'TopComb.CechBorel.surjective_relMap_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.surjective_relMap_top

#check TopComb.CechBorel.finiteDimensional_relative_of_bijective_pull
/-- info: 'TopComb.CechBorel.finiteDimensional_relative_of_bijective_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.finiteDimensional_relative_of_bijective_pull

#check TopComb.CechBorel.finiteDimensional_of_bijective_pull
/-- info: 'TopComb.CechBorel.finiteDimensional_of_bijective_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.finiteDimensional_of_bijective_pull

#check TopComb.CechBorel.pairCup
/-- info: 'TopComb.CechBorel.pairCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pairCup

#check TopComb.CechBorel.pairCup_assoc
/-- info: 'TopComb.CechBorel.pairCup_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pairCup_assoc

#check TopComb.CechBorel.borelOne_pairCup
/-- info: 'TopComb.CechBorel.borelOne_pairCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelOne_pairCup

#check TopComb.CechBorel.borelCup_comm
/-- info: 'TopComb.CechBorel.borelCup_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelCup_comm

#check TopComb.CechBorel.act_pairCup
/-- info: 'TopComb.CechBorel.act_pairCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.act_pairCup

#check TopComb.CechBorel.pairCup_act
/-- info: 'TopComb.CechBorel.pairCup_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pairCup_act

#check TopComb.CechBorel.kernelCup
/-- info: 'TopComb.CechBorel.kernelCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.kernelCup

#check TopComb.CechBorel.toKernelConnecting_pairCup
/-- info: 'TopComb.CechBorel.toKernelConnecting_pairCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toKernelConnecting_pairCup

#check TopComb.CechBorel.fromKernelConnecting_kernelCup
/-- info: 'TopComb.CechBorel.fromKernelConnecting_kernelCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fromKernelConnecting_kernelCup

#check TopComb.CechBorel.coeffCohomologyMap_scalarCup
/-- info: 'TopComb.CechBorel.coeffCohomologyMap_scalarCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffCohomologyMap_scalarCup

#check TopComb.CechBorel.toCech_pairCup
/-- info: 'TopComb.CechBorel.toCech_pairCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCech_pairCup

#check TopComb.CechBorel.shapiroIso_cup
/-- info: 'TopComb.CechBorel.shapiroIso_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.shapiroIso_cup

#check TopComb.CechBorel.kernelToCech_kernelCup
/-- info: 'TopComb.CechBorel.kernelToCech_kernelCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.kernelToCech_kernelCup

#check TopComb.CechBorel.diffToKernel_pairCup
/-- info: 'TopComb.CechBorel.diffToKernel_pairCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.diffToKernel_pairCup

#check TopComb.CechBorel.coeffCohomologyMap_eq_zero
/-- info: 'TopComb.CechBorel.coeffCohomologyMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffCohomologyMap_eq_zero

#check TopComb.CechBorel.diffPow
/-- info: 'TopComb.CechBorel.diffPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.diffPow

#check TopComb.CechBorel.diffPow_prime
/-- info: 'TopComb.CechBorel.diffPow_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.diffPow_prime

#check TopComb.CechBorel.iterate_kernelToCech_diffToKernel
/-- info: 'TopComb.CechBorel.iterate_kernelToCech_diffToKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.iterate_kernelToCech_diffToKernel

#check TopComb.Cech.exists_smul_one_eq_of_finrank_eq_one
/-- info: 'TopComb.Cech.exists_smul_one_eq_of_finrank_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_smul_one_eq_of_finrank_eq_one

#check TopComb.Cech.finrank_zero_eq_one_of_connectedSpace
/-- info: 'TopComb.Cech.finrank_zero_eq_one_of_connectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_zero_eq_one_of_connectedSpace

#check TopComb.Cech.exists_eq_algebraMap
/-- info: 'TopComb.Cech.exists_eq_algebraMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_eq_algebraMap

#check TopComb.Cech.finrank_of_totalRank_one
/-- info: 'TopComb.Cech.finrank_of_totalRank_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_of_totalRank_one

#check TopComb.Cech.totalRank_of_isEmpty
/-- info: 'TopComb.Cech.totalRank_of_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.totalRank_of_isEmpty

#check TopComb.CechBorel.exists_sphere_part
/-- info: 'TopComb.CechBorel.exists_sphere_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_sphere_part

#check TopComb.CechBorel.exists_parts_of_zero
/-- info: 'TopComb.CechBorel.exists_parts_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_parts_of_zero

#check TopComb.CechBorel.connected_case
/-- info: 'TopComb.CechBorel.connected_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.connected_case

#check TopComb.CechBorel.projective_component_case
/-- info: 'TopComb.CechBorel.projective_component_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.projective_component_case

#check TopComb.CechBorel.involution_sphereProduct
/-- info: 'TopComb.CechBorel.involution_sphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.involution_sphereProduct

#check TopComb.CechBorel.pointedCup
/-- info: 'TopComb.CechBorel.pointedCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pointedCup

#check TopComb.CechBorel.pointedCup_eq
/-- info: 'TopComb.CechBorel.pointedCup_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pointedCup_eq

#check TopComb.CechBorel.fromPoint_eq_act
/-- info: 'TopComb.CechBorel.fromPoint_eq_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fromPoint_eq_act

#check TopComb.CechBorel.exists_fromPoint_restrict
/-- info: 'TopComb.CechBorel.exists_fromPoint_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_fromPoint_restrict

#check TopComb.CechBorel.exists_class_vanishing_at_point
/-- info: 'TopComb.CechBorel.exists_class_vanishing_at_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_class_vanishing_at_point

#check TopComb.CechBorel.toCech_sum_act
/-- info: 'TopComb.CechBorel.toCech_sum_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCech_sum_act

#check TopComb.CechBorel.tSum
/-- info: 'TopComb.CechBorel.tSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tSum

#check TopComb.CechBorel.wSum
/-- info: 'TopComb.CechBorel.wSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.wSum

#check TopComb.CechBorel.exists_class_vanishing_at_point_sum
/-- info: 'TopComb.CechBorel.exists_class_vanishing_at_point_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_class_vanishing_at_point_sum

#check TopComb.CechBorel.exists_class_vanishing_at_point_wSum
/-- info: 'TopComb.CechBorel.exists_class_vanishing_at_point_wSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_class_vanishing_at_point_wSum

#check TopComb.Cech.RelCohomology
/-- info: 'TopComb.Cech.RelCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.RelCohomology

#check TopComb.Cech.RelCohomologyIn
/-- info: 'TopComb.Cech.RelCohomologyIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.RelCohomologyIn

#check TopComb.Cech.lhCup
/-- info: 'TopComb.Cech.lhCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lhCup

#check TopComb.Cech.lhCup_apply
/-- info: 'TopComb.Cech.lhCup_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lhCup_apply

#check TopComb.Cech.lhMap
/-- info: 'TopComb.Cech.lhMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lhMap

#check TopComb.Cech.IsLerayHirsch
/-- info: 'TopComb.Cech.IsLerayHirsch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLerayHirsch

#check TopComb.Cech.lhCupIn
/-- info: 'TopComb.Cech.lhCupIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lhCupIn

#check TopComb.Cech.lhCupIn_apply
/-- info: 'TopComb.Cech.lhCupIn_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lhCupIn_apply

#check TopComb.Cech.lhMapIn
/-- info: 'TopComb.Cech.lhMapIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lhMapIn

#check TopComb.Cech.IsLerayHirschIn
/-- info: 'TopComb.Cech.IsLerayHirschIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLerayHirschIn

#check TopComb.Cech.cohomologyMapOfSubset_lhCup
/-- info: 'TopComb.Cech.cohomologyMapOfSubset_lhCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMapOfSubset_lhCup

#check TopComb.Cech.cohomologyToIn_lhCup
/-- info: 'TopComb.Cech.cohomologyToIn_lhCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyToIn_lhCup

#check TopComb.Cech.lof_cohomologyInConnecting_lhCupIn
/-- info: 'TopComb.Cech.lof_cohomologyInConnecting_lhCupIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lof_cohomologyInConnecting_lhCupIn

#check TopComb.Cech.totalRestrict
/-- info: 'TopComb.Cech.totalRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.totalRestrict

#check TopComb.Cech.totalToIn
/-- info: 'TopComb.Cech.totalToIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.totalToIn

#check TopComb.Cech.totalConnecting
/-- info: 'TopComb.Cech.totalConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.totalConnecting

#check TopComb.Cech.exact_totalRestrict_totalToIn
/-- info: 'TopComb.Cech.exact_totalRestrict_totalToIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_totalRestrict_totalToIn

#check TopComb.Cech.exact_totalToIn_totalConnecting
/-- info: 'TopComb.Cech.exact_totalToIn_totalConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_totalToIn_totalConnecting

#check TopComb.Cech.exact_totalConnecting_totalRestrict
/-- info: 'TopComb.Cech.exact_totalConnecting_totalRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_totalConnecting_totalRestrict

#check TopComb.Cech.totalRestrict_lhMap
/-- info: 'TopComb.Cech.totalRestrict_lhMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.totalRestrict_lhMap

#check TopComb.Cech.totalToIn_lhMap
/-- info: 'TopComb.Cech.totalToIn_lhMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.totalToIn_lhMap

#check TopComb.Cech.totalConnecting_lhMapIn
/-- info: 'TopComb.Cech.totalConnecting_lhMapIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.totalConnecting_lhMapIn

#check TopComb.Cech.IsLerayHirsch.of_in_left
/-- info: 'TopComb.Cech.IsLerayHirsch.of_in_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLerayHirsch.of_in_left

#check TopComb.Cech.IsLerayHirsch.of_in_right
/-- info: 'TopComb.Cech.IsLerayHirsch.of_in_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLerayHirsch.of_in_right

#check TopComb.Cech.subsingleton_total
/-- info: 'TopComb.Cech.subsingleton_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_total

#check TopComb.Cech.subsingleton_tensorProduct
/-- info: 'TopComb.Cech.subsingleton_tensorProduct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_tensorProduct

#check TopComb.Cech.isLerayHirsch_of_eq_univ
/-- info: 'TopComb.Cech.isLerayHirsch_of_eq_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isLerayHirsch_of_eq_univ

#check TopComb.Cech.image_mem_nhdsSet_of_isClosedMap
/-- info: 'TopComb.Cech.image_mem_nhdsSet_of_isClosedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.image_mem_nhdsSet_of_isClosedMap

#check TopComb.Cech.bijective_cohomologyMap_image_of_isClosedMap
/-- info: 'TopComb.Cech.bijective_cohomologyMap_image_of_isClosedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_image_of_isClosedMap

#check TopComb.Cech.bijective_cohomologyMap_of_isClosedMap
/-- info: 'TopComb.Cech.bijective_cohomologyMap_of_isClosedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_of_isClosedMap

#check TopComb.Cech.bijective_cohomologyInMap_of_isClosedMap
/-- info: 'TopComb.Cech.bijective_cohomologyInMap_of_isClosedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyInMap_of_isClosedMap

#check TopComb.Cech.cohomologyInMap_lhCupIn
/-- info: 'TopComb.Cech.cohomologyInMap_lhCupIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInMap_lhCupIn

#check TopComb.Cech.bijective_rTensor
/-- info: 'TopComb.Cech.bijective_rTensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_rTensor

#check TopComb.Cech.bijective_lmap
/-- info: 'TopComb.Cech.bijective_lmap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_lmap

#check TopComb.Cech.IsLerayHirschIn.of_model
/-- info: 'TopComb.Cech.IsLerayHirschIn.of_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLerayHirschIn.of_model

#check TopComb.CechBorel.TTorsion
/-- info: 'TopComb.CechBorel.TTorsion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.TTorsion

#check TopComb.CechBorel.TTorsion.smul
/-- info: 'TopComb.CechBorel.TTorsion.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.TTorsion.smul

#check TopComb.CechBorel.TTorsion.pairCup
/-- info: 'TopComb.CechBorel.TTorsion.pairCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.TTorsion.pairCup

#check TopComb.CechBorel.TTorsion.eq_zero_of_large
/-- info: 'TopComb.CechBorel.TTorsion.eq_zero_of_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.TTorsion.eq_zero_of_large

#check TopComb.CechBorel.kernelToCech_diffToKernel_eq_zero
/-- info: 'TopComb.CechBorel.kernelToCech_diffToKernel_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.kernelToCech_diffToKernel_eq_zero

#check TopComb.CechBorel.TTorsion.eq_zero
/-- info: 'TopComb.CechBorel.TTorsion.eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.TTorsion.eq_zero

#check TopComb.CechBorel.totallyNonhomologous_pair
/-- info: 'TopComb.CechBorel.totallyNonhomologous_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.totallyNonhomologous_pair

#check TopComb.Cech.PairGroup
/-- info: 'TopComb.Cech.PairGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.PairGroup

#check TopComb.Cech.pairCup
/-- info: 'TopComb.Cech.pairCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairCup

#check TopComb.Cech.pairCup_assoc
/-- info: 'TopComb.Cech.pairCup_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairCup_assoc

#check TopComb.Cech.one_pairCup
/-- info: 'TopComb.Cech.one_pairCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.one_pairCup

#check TopComb.Cech.pairCup_one
/-- info: 'TopComb.Cech.pairCup_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairCup_one

#check TopComb.Cech.pairCup_comm
/-- info: 'TopComb.Cech.pairCup_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairCup_comm

#check TopComb.Cech.pairCup_left_comm
/-- info: 'TopComb.Cech.pairCup_left_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairCup_left_comm

#check TopComb.Cech.relMap
/-- info: 'TopComb.Cech.relMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relMap

#check TopComb.Cech.relMap_cup
/-- info: 'TopComb.Cech.relMap_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relMap_cup

#check TopComb.Cech.relMap_comp
/-- info: 'TopComb.Cech.relMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relMap_comp

#check TopComb.Cech.relMap_id
/-- info: 'TopComb.Cech.relMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relMap_id

#check TopComb.Cech.IsPoincareDualityPair
/-- info: 'TopComb.Cech.IsPoincareDualityPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsPoincareDualityPair

#check TopComb.Cech.IsPoincareDualityPair.finite_top
/-- info: 'TopComb.Cech.IsPoincareDualityPair.finite_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsPoincareDualityPair.finite_top

#check TopComb.Cech.IsPoincareDualityPair.exists_pairCup_ne_zero
/-- info: 'TopComb.Cech.IsPoincareDualityPair.exists_pairCup_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsPoincareDualityPair.exists_pairCup_ne_zero

#check TopComb.Cech.IsPoincareDualityPair.exists_pairCup_ne_zero'
/-- info: 'TopComb.Cech.IsPoincareDualityPair.exists_pairCup_ne_zero'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsPoincareDualityPair.exists_pairCup_ne_zero'

#check TopComb.Cech.IsPoincareDualityPair.finite_relative_and_finrank_eq
/-- info: 'TopComb.Cech.IsPoincareDualityPair.finite_relative_and_finrank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsPoincareDualityPair.finite_relative_and_finrank_eq

#check TopComb.Cech.IsPoincareDualityPair.finite_relative
/-- info: 'TopComb.Cech.IsPoincareDualityPair.finite_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsPoincareDualityPair.finite_relative

#check TopComb.Cech.relRestrict
/-- info: 'TopComb.Cech.relRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relRestrict

#check TopComb.Cech.bijective_relRestrict_prod
/-- info: 'TopComb.Cech.bijective_relRestrict_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_relRestrict_prod

#check TopComb.Cech.ext_relRestrict
/-- info: 'TopComb.Cech.ext_relRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ext_relRestrict

#check TopComb.Cech.clopenEquiv
/-- info: 'TopComb.Cech.clopenEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.clopenEquiv

#check TopComb.Cech.extendZero
/-- info: 'TopComb.Cech.extendZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.extendZero

#check TopComb.Cech.clopenEquiv_extendZero
/-- info: 'TopComb.Cech.clopenEquiv_extendZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.clopenEquiv_extendZero

#check TopComb.Cech.restrict_extendZero
/-- info: 'TopComb.Cech.restrict_extendZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrict_extendZero

#check TopComb.Cech.restrict_compl_extendZero
/-- info: 'TopComb.Cech.restrict_compl_extendZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrict_compl_extendZero

#check TopComb.Cech.injective_extendZero
/-- info: 'TopComb.Cech.injective_extendZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_extendZero

#check TopComb.Cech.pairCup_extendZero
/-- info: 'TopComb.Cech.pairCup_extendZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairCup_extendZero

#check TopComb.Cech.IsCohomologySphereProduct.finrank_eq
/-- info: 'TopComb.Cech.IsCohomologySphereProduct.finrank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCohomologySphereProduct.finrank_eq

#check TopComb.Cech.IsCohomologySphereProduct.subsingleton
/-- info: 'TopComb.Cech.IsCohomologySphereProduct.subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCohomologySphereProduct.subsingleton

#check TopComb.Cech.sum_Ico_ite
/-- info: 'TopComb.Cech.sum_Ico_ite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sum_Ico_ite

#check TopComb.Cech.IsCohomologySphereProduct.sum_Ico
/-- info: 'TopComb.Cech.IsCohomologySphereProduct.sum_Ico' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCohomologySphereProduct.sum_Ico

#check TopComb.Cech.IsCohomologySphereProduct.totalRank_eq
/-- info: 'TopComb.Cech.IsCohomologySphereProduct.totalRank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCohomologySphereProduct.totalRank_eq

#check TopComb.Cech.IsCohomologySphereProduct.isPoincareDualityPair
/-- info: 'TopComb.Cech.IsCohomologySphereProduct.isPoincareDualityPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCohomologySphereProduct.isPoincareDualityPair

#check TopComb.Cech.IsCohomologyProjectiveSpace.low_degrees
/-- info: 'TopComb.Cech.IsCohomologyProjectiveSpace.low_degrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCohomologyProjectiveSpace.low_degrees

#check TopComb.CechBorel.totalRank_le_two
/-- info: 'TopComb.CechBorel.totalRank_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.totalRank_le_two

#check TopComb.Cech.finiteDimensional_of_isClopen
/-- info: 'TopComb.Cech.finiteDimensional_of_isClopen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finiteDimensional_of_isClopen

#check TopComb.Cech.finrank_eq_add_compl
/-- info: 'TopComb.Cech.finrank_eq_add_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_eq_add_compl

#check TopComb.Cech.subsingleton_of_isClopen
/-- info: 'TopComb.Cech.subsingleton_of_isClopen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_of_isClopen

#check TopComb.Cech.totalRank
/-- info: 'TopComb.Cech.totalRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.totalRank

#check TopComb.Cech.totalRank_eq_add_compl
/-- info: 'TopComb.Cech.totalRank_eq_add_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.totalRank_eq_add_compl

#check TopComb.Cech.totalRank_union
/-- info: 'TopComb.Cech.totalRank_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.totalRank_union

#check TopComb.Cech.totalRank_pos
/-- info: 'TopComb.Cech.totalRank_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.totalRank_pos

#check TopComb.Cech.exists_decomposition_of_finrank_four
/-- info: 'TopComb.Cech.exists_decomposition_of_finrank_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_decomposition_of_finrank_four

#check TopComb.Cech.groupEquiv
/-- info: 'TopComb.Cech.groupEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.groupEquiv

#check TopComb.Cech.IsPoincareDualityPair.of_homeomorph
/-- info: 'TopComb.Cech.IsPoincareDualityPair.of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsPoincareDualityPair.of_homeomorph

#check TopComb.CechBorel.subsingleton_fixedPoints
/-- info: 'TopComb.CechBorel.subsingleton_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.subsingleton_fixedPoints

#check TopComb.CechBorel.finiteDimensional_and_sum_finrank_fixedPoints_le
/-- info: 'TopComb.CechBorel.finiteDimensional_and_sum_finrank_fixedPoints_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.finiteDimensional_and_sum_finrank_fixedPoints_le

#check TopComb.CechBorel.gradedEulerChar_modEq_two
/-- info: 'TopComb.CechBorel.gradedEulerChar_modEq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.gradedEulerChar_modEq_two

#check TopComb.CechBorel.totalRank_fixedPoints_modEq
/-- info: 'TopComb.CechBorel.totalRank_fixedPoints_modEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.totalRank_fixedPoints_modEq

#check TopComb.Cech.IsSocle
/-- info: 'TopComb.Cech.IsSocle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsSocle

#check TopComb.CechBorel.pairPull
/-- info: 'TopComb.CechBorel.pairPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pairPull

#check TopComb.CechBorel.pairPull_cup
/-- info: 'TopComb.CechBorel.pairPull_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pairPull_cup

#check TopComb.CechBorel.pairPull_act
/-- info: 'TopComb.CechBorel.pairPull_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pairPull_act

#check TopComb.CechBorel.pairPull_wAct
/-- info: 'TopComb.CechBorel.pairPull_wAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pairPull_wAct

#check TopComb.CechBorel.toCech_pairPull
/-- info: 'TopComb.CechBorel.toCech_pairPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCech_pairPull

#check TopComb.CechBorel.fromBase_pairCup
/-- info: 'TopComb.CechBorel.fromBase_pairCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fromBase_pairCup

#check TopComb.CechBorel.smul_subset_of_trivial
/-- info: 'TopComb.CechBorel.smul_subset_of_trivial' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.smul_subset_of_trivial

#check TopComb.CechBorel.continuousConstSMul_of_trivial
/-- info: 'TopComb.CechBorel.continuousConstSMul_of_trivial' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.continuousConstSMul_of_trivial

#check TopComb.CechBorel.exists_sum_fromBase
/-- info: 'TopComb.CechBorel.exists_sum_fromBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_sum_fromBase

#check TopComb.CechBorel.eq_zero_of_wAct_fromBase
/-- info: 'TopComb.CechBorel.eq_zero_of_wAct_fromBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.eq_zero_of_wAct_fromBase

#check TopComb.CechBorel.injective_wAct_fromBase
/-- info: 'TopComb.CechBorel.injective_wAct_fromBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.injective_wAct_fromBase

#check TopComb.CechBorel.exists_eigenvalue
/-- info: 'TopComb.CechBorel.exists_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_eigenvalue

#check TopComb.CechBorel.eq_zero_of_coord_eq_zero
/-- info: 'TopComb.CechBorel.eq_zero_of_coord_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.eq_zero_of_coord_eq_zero

#check TopComb.Cech.exists_sphere_cube
/-- info: 'TopComb.Cech.exists_sphere_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_sphere_cube

#check TopComb.Cech.bijective_crossMap_sphere
/-- info: 'TopComb.Cech.bijective_crossMap_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_crossMap_sphere

#check TopComb.Cech.HasSphereBasis
/-- info: 'TopComb.Cech.HasSphereBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.HasSphereBasis

#check TopComb.Cech.IsModCohomologySphere.hasSphereBasis
/-- info: 'TopComb.Cech.IsModCohomologySphere.hasSphereBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsModCohomologySphere.hasSphereBasis

#check TopComb.Cech.hasSphereBasis_zero
/-- info: 'TopComb.Cech.hasSphereBasis_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hasSphereBasis_zero

#check TopComb.Cech.hasSphereBasis_sphere
/-- info: 'TopComb.Cech.hasSphereBasis_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hasSphereBasis_sphere

#check TopComb.Cech.crossMap_tmul
/-- info: 'TopComb.Cech.crossMap_tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.crossMap_tmul

#check TopComb.Cech.exists_basis_eq
/-- info: 'TopComb.Cech.exists_basis_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_basis_eq

#check TopComb.Cech.HasSphereBasis.prod
/-- info: 'TopComb.Cech.HasSphereBasis.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.HasSphereBasis.prod

#check TopComb.Cech.isCohomologySphereProduct_spheres
/-- info: 'TopComb.Cech.isCohomologySphereProduct_spheres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isCohomologySphereProduct_spheres

#check TopComb.Cech.IsPoincareDualityPair.injective_relMap
/-- info: 'TopComb.Cech.IsPoincareDualityPair.injective_relMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsPoincareDualityPair.injective_relMap

#check TopComb.bijective_of_sum_finrank_eq
/-- info: 'TopComb.bijective_of_sum_finrank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_of_sum_finrank_eq

#check TopComb.CechBorel.fixedAction
/-- info: 'TopComb.CechBorel.fixedAction' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedAction

#check TopComb.CechBorel.fixedAction_smul
/-- info: 'TopComb.CechBorel.fixedAction_smul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedAction_smul

#check TopComb.CechBorel.val_smul_fixed
/-- info: 'TopComb.CechBorel.val_smul_fixed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.val_smul_fixed

#check TopComb.CechBorel.bijective_pairPull_fixed
/-- info: 'TopComb.CechBorel.bijective_pairPull_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_pairPull_fixed

#check TopComb.CechBorel.paracompactSpace_fixedPoints
/-- info: 'TopComb.CechBorel.paracompactSpace_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.paracompactSpace_fixedPoints

#check TopComb.CechBorel.isPoincareDualityPair_fixedPoints
/-- info: 'TopComb.CechBorel.isPoincareDualityPair_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isPoincareDualityPair_fixedPoints

#check TopComb.totalShiftMap
/-- info: 'TopComb.totalShiftMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.totalShiftMap

#check TopComb.totalShiftMap_lof
/-- info: 'TopComb.totalShiftMap_lof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.totalShiftMap_lof

#check TopComb.totalShiftMap_apply_succ
/-- info: 'TopComb.totalShiftMap_apply_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.totalShiftMap_apply_succ

#check TopComb.totalShiftMap_apply_zero
/-- info: 'TopComb.totalShiftMap_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.totalShiftMap_apply_zero

#check TopComb.exists_directSum_apply
/-- info: 'TopComb.exists_directSum_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_directSum_apply

#check TopComb.exists_support
/-- info: 'TopComb.exists_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_support

#check TopComb.exact_lmap
/-- info: 'TopComb.exact_lmap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_lmap

#check TopComb.exact_lmap_totalShiftMap
/-- info: 'TopComb.exact_lmap_totalShiftMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_lmap_totalShiftMap

#check TopComb.exact_totalShiftMap_lmap
/-- info: 'TopComb.exact_totalShiftMap_lmap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_totalShiftMap_lmap

#check TopComb.totalPairing
/-- info: 'TopComb.totalPairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.totalPairing

#check TopComb.totalPairing_lof
/-- info: 'TopComb.totalPairing_lof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.totalPairing_lof

#check TopComb.tensor_total_ext
/-- info: 'TopComb.tensor_total_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tensor_total_ext

#check TopComb.bijective_of_triangle
/-- info: 'TopComb.bijective_of_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_of_triangle
