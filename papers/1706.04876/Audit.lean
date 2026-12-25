module

import MetricReconstruction
import TopComb.Cohomology.DualityCochainSupports
import TopComb.Cohomology.DualityMayerVietorisChains
import TopComb.Cohomology.DualitySmallChains
import TopComb.Cohomology.DualityDirectedUnion
import TopComb.Cohomology.SimplicialRelativeCapExcision
import TopComb.Homotopy.SphereFibrationProjection
import TopComb.Cohomology.CapBoundarySupports
import TopComb.Cohomology.CapDualitySupports
import TopComb.Cohomology.ComplementMayerVietorisCochains
import TopComb.Cohomology.RelativeChainRestriction
import TopComb.Cohomology.SingularComplementSplit
import TopComb.Cohomology.SingularComplementRepresentative
import TopComb.Cohomology.RelativeExcisionChains
import TopComb.Cohomology.CapMayerVietorisChains
import TopComb.Cohomology.CapOnChainLift
import TopComb.Cohomology.CapSplitRepresentative
import TopComb.Cohomology.CapSingularCover
import TopComb.Cohomology.DualityCoverRepresentative
import TopComb.Cohomology.DualitySmallOverlap
import TopComb.Cohomology.CapCoverComparison
import TopComb.Cohomology.CapDualityMayerVietoris
import TopComb.Cohomology.CapDualityMayerVietorisGlobal
import TopComb.Cohomology.CapDualityConvexChart
import TopComb.Cohomology.CapDualityOpenCover
import TopComb.Cohomology.DualityOpenUnion
import TopComb.Cohomology.MayerVietorisDirected
import TopComb.Cohomology.PoincareDuality
import TopComb.Cohomology.CompactSupportBoundaryExcision
import TopComb.GroupTheory.DeterminantCocycle
import TopComb.GroupTheory.InflationTwo
import TopComb.GroupTheory.CentralExtensionCohomology
import TopComb.Cohomology.DualityOverlapChains
import TopComb.Cohomology.SmallPairExcision
import TopComb.Convex.CATZero

/-! Statements of the formalized results of arXiv:1706.04876 and a `#print axioms` guard for
each. -/

#check MetricReconstruction.powerRips_isEmpty_zero
/--
info: 'MetricReconstruction.powerRips_isEmpty_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.powerRips_isEmpty_zero

#check MetricReconstruction.powerRips_nonempty_iff
/--
info: 'MetricReconstruction.powerRips_nonempty_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.powerRips_nonempty_iff

#check MetricReconstruction.powerRips_interleaving_of_edistortion_le
/--
info: 'MetricReconstruction.powerRips_interleaving_of_edistortion_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.powerRips_interleaving_of_edistortion_le

#check MetricReconstruction.powerRips_interleaving_of_correspondenceEGHDist_lt
/--
info: 'MetricReconstruction.powerRips_interleaving_of_correspondenceEGHDist_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.powerRips_interleaving_of_correspondenceEGHDist_lt

#check MetricReconstruction.powerRips_interleavingDist_le
/--
info: 'MetricReconstruction.powerRips_interleavingDist_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.powerRips_interleavingDist_le

#check MetricReconstruction.powerRips_interleavingDist_le_ghDist
/--
info: 'MetricReconstruction.powerRips_interleavingDist_le_ghDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.powerRips_interleavingDist_le_ghDist

#check TopComb.ComplexThickening

#check TopComb.vietorisRipsLt

#check TopComb.vietorisRipsLe

#check TopComb.cechLt

#check TopComb.cechLe

#check TopComb.IsRThickening

#check MetricReconstruction.linearExtEuclidean

#check MetricReconstruction.exampleSet

#check MetricReconstruction.circleW

#check MetricReconstruction.circleWChordal

#check MetricReconstruction.IsRegularTriangle

#check MetricReconstruction.SO2

#check MetricReconstruction.rotation

#check MetricReconstruction.A3

#check MetricReconstruction.SO2ModA3

#check TopComb.QuotientJoin

#check TopComb.Examples.Sphere

#check MetricReconstruction.karcherFun

#check MetricReconstruction.remarkA2X

#check MetricReconstruction.remarkA2Y

#check MetricReconstruction.lemmaA3X

#check MetricReconstruction.lemmaA3Y

#check MetricReconstruction.cumLaw

#check MetricReconstruction.exampleFun

#check MetricReconstruction.exampleSeq

#check TopComb.ComplexThickening.ofRealization

#check MetricReconstruction.lemma_3_6

/--
info: 'MetricReconstruction.lemma_3_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.lemma_3_6

#check MetricReconstruction.isRThickening_vietorisRipsLt

/--
info: 'MetricReconstruction.isRThickening_vietorisRipsLt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isRThickening_vietorisRipsLt

#check MetricReconstruction.isRThickening_vietorisRipsLe

/--
info: 'MetricReconstruction.isRThickening_vietorisRipsLe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isRThickening_vietorisRipsLe

#check MetricReconstruction.isRThickening_cechLt

/--
info: 'MetricReconstruction.isRThickening_cechLt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isRThickening_cechLt

#check MetricReconstruction.isRThickening_cechLe

/--
info: 'MetricReconstruction.isRThickening_cechLe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isRThickening_cechLe

#check MetricReconstruction.main_theorem_1_lt

/--
info: 'MetricReconstruction.main_theorem_1_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.main_theorem_1_lt

#check MetricReconstruction.main_theorem_1_le

/--
info: 'MetricReconstruction.main_theorem_1_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.main_theorem_1_le

#check MetricReconstruction.vietorisRipsLt_zero_isEmpty

/--
info: 'MetricReconstruction.vietorisRipsLt_zero_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLt_zero_isEmpty

#check MetricReconstruction.vietorisRipsLeZeroIsometryEquiv

/--
info: 'MetricReconstruction.vietorisRipsLeZeroIsometryEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLeZeroIsometryEquiv

#check MetricReconstruction.image_mem_vietorisRipsLe

/--
info: 'MetricReconstruction.image_mem_vietorisRipsLe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.image_mem_vietorisRipsLe

#check MetricReconstruction.lemma_3_7

/--
info: 'MetricReconstruction.lemma_3_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.lemma_3_7

#check MetricReconstruction.remark_3_8

/--
info: 'MetricReconstruction.remark_3_8' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.remark_3_8

#check MetricReconstruction.lemma_3_9_dist_le

/--
info: 'MetricReconstruction.lemma_3_9_dist_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.lemma_3_9_dist_le

#check MetricReconstruction.remark_4_3_continuous

/--
info: 'MetricReconstruction.remark_4_3_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.remark_4_3_continuous

#check MetricReconstruction.remark_4_3_le

/--
info: 'MetricReconstruction.remark_4_3_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.remark_4_3_le

#check MetricReconstruction.remark_4_3_lt

/--
info: 'MetricReconstruction.remark_4_3_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.remark_4_3_lt

#check MetricReconstruction.lemma_A_1_vietorisRipsLe

/--
info: 'MetricReconstruction.lemma_A_1_vietorisRipsLe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.lemma_A_1_vietorisRipsLe

#check MetricReconstruction.lemma_A_1_vietorisRipsLt

/--
info: 'MetricReconstruction.lemma_A_1_vietorisRipsLt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.lemma_A_1_vietorisRipsLt

#check MetricReconstruction.lemma_A_1_cechLt

/--
info: 'MetricReconstruction.lemma_A_1_cechLt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.lemma_A_1_cechLt

#check MetricReconstruction.lemma_A_1_cechLe

/--
info: 'MetricReconstruction.lemma_A_1_cechLe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.lemma_A_1_cechLe

#check MetricReconstruction.correspondenceEGHDist_complexThickening_le

/--
info: 'MetricReconstruction.correspondenceEGHDist_complexThickening_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.correspondenceEGHDist_complexThickening_le

#check MetricReconstruction.correspondenceEGHDist_twoPoint_interval

/--
info: 'MetricReconstruction.correspondenceEGHDist_twoPoint_interval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.correspondenceEGHDist_twoPoint_interval

#check MetricReconstruction.remark_A_2_le

/--
info: 'MetricReconstruction.remark_A_2_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.remark_A_2_le

#check MetricReconstruction.remark_A_2_lt

/--
info: 'MetricReconstruction.remark_A_2_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.remark_A_2_lt

#check MetricReconstruction.lemma_A_3_le

/--
info: 'MetricReconstruction.lemma_A_3_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.lemma_A_3_le

#check MetricReconstruction.lemma_A_3_example

/--
info: 'MetricReconstruction.lemma_A_3_example' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.lemma_A_3_example

#check MetricReconstruction.lemma_A_3_example_lt

/--
info: 'MetricReconstruction.lemma_A_3_example_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.lemma_A_3_example_lt

#check MetricReconstruction.not_forall_correspondenceEGHDist_le_finiteProbability

/--
info: 'MetricReconstruction.not_forall_correspondenceEGHDist_le_finiteProbability' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.not_forall_correspondenceEGHDist_le_finiteProbability

#check MetricReconstruction.hausdorffEDist_range_map_finiteProbability

/--
info: 'MetricReconstruction.hausdorffEDist_range_map_finiteProbability' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.hausdorffEDist_range_map_finiteProbability

#check MetricReconstruction.dist_cumLaw_le

/--
info: 'MetricReconstruction.dist_cumLaw_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.dist_cumLaw_le

#check MetricReconstruction.dist_le_abs_positionMean_sub_add

/--
info: 'MetricReconstruction.dist_le_abs_positionMean_sub_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.dist_le_abs_positionMean_sub_add

#check MetricReconstruction.retractionHomotopyEquiv

/--
info: 'MetricReconstruction.retractionHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.retractionHomotopyEquiv

#check MetricReconstruction.isFrechetBarycenter_two_iff

/--
info: 'MetricReconstruction.isFrechetBarycenter_two_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isFrechetBarycenter_two_iff

#check MetricReconstruction.lemma_3_9

/--
info: 'MetricReconstruction.lemma_3_9' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.lemma_3_9

#check MetricReconstruction.remark_5_1

/--
info: 'MetricReconstruction.remark_5_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.remark_5_1

#check MetricReconstruction.lemma_5_2

/--
info: 'MetricReconstruction.lemma_5_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.lemma_5_2

#check MetricReconstruction.lemma_5_2_lipschitzWith

/--
info: 'MetricReconstruction.lemma_5_2_lipschitzWith' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.lemma_5_2_lipschitzWith

#check MetricReconstruction.realization_bijective

/--
info: 'MetricReconstruction.realization_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.realization_bijective

#check MetricReconstruction.proposition_6_1

/--
info: 'MetricReconstruction.proposition_6_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.proposition_6_1

#check MetricReconstruction.proposition_6_2

/--
info: 'MetricReconstruction.proposition_6_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.proposition_6_2

#check MetricReconstruction.IsLocallyFinite

#check MetricReconstruction.realizationEquiv

#check TopComb.vietorisRipsLtComplex

#check TopComb.vietorisRipsLeComplex

#check MetricReconstruction.vertexStar

#check MetricReconstruction.faceBarycenter

#check MetricReconstruction.remarkSeq

#check MetricReconstruction.remarkLimit

#check MetricReconstruction.realizationFunctor

#check MetricReconstruction.thickeningFunctor

#check TopComb.cechLtComplex

#check TopComb.cechLeComplex

#check MetricReconstruction.vietorisRipsLtFiltration

#check MetricReconstruction.vietorisRipsLeFiltration

#check MetricReconstruction.cechLtFiltration

#check MetricReconstruction.cechLeFiltration

#check MetricReconstruction.sphereMean

#check MetricReconstruction.sphereProjection

#check MetricReconstruction.Crushing

#check MetricReconstruction.Crushing.BoundedSpeed

#check MetricReconstruction.skeleton

#check MetricReconstruction.proposition_6_3

/--
info: 'MetricReconstruction.proposition_6_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.proposition_6_3

#check MetricReconstruction.corollary_6_4

/--
info: 'MetricReconstruction.corollary_6_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.corollary_6_4

#check MetricReconstruction.not_continuous_symm_bot_real

/--
info: 'MetricReconstruction.not_continuous_symm_bot_real' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.not_continuous_symm_bot_real

#check MetricReconstruction.main_theorem_2_lt

/--
info: 'MetricReconstruction.main_theorem_2_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.main_theorem_2_lt

#check MetricReconstruction.main_theorem_2_le

/--
info: 'MetricReconstruction.main_theorem_2_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.main_theorem_2_le

#check MetricReconstruction.iInter_vertexStar

/--
info: 'MetricReconstruction.iInter_vertexStar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.iInter_vertexStar

#check MetricReconstruction.iUnion_vertexStar

/--
info: 'MetricReconstruction.iUnion_vertexStar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.iUnion_vertexStar

#check MetricReconstruction.vertexStar_nonempty_iff

/--
info: 'MetricReconstruction.vertexStar_nonempty_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vertexStar_nonempty_iff

#check MetricReconstruction.nerve_vertexStar

/--
info: 'MetricReconstruction.nerve_vertexStar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nerve_vertexStar

#check MetricReconstruction.contractibleSpace_vertexStar

/--
info: 'MetricReconstruction.contractibleSpace_vertexStar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.contractibleSpace_vertexStar

#check MetricReconstruction.remark_6_5

/--
info: 'MetricReconstruction.remark_6_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.remark_6_5

#check MetricReconstruction.proposition_6_6

/--
info: 'MetricReconstruction.proposition_6_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.proposition_6_6

#check MetricReconstruction.main_theorem_3_lt

/--
info: 'MetricReconstruction.main_theorem_3_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.main_theorem_3_lt

#check MetricReconstruction.main_theorem_3_le

/--
info: 'MetricReconstruction.main_theorem_3_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.main_theorem_3_le

#check MetricReconstruction.remark_6_7

/--
info: 'MetricReconstruction.remark_6_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.remark_6_7

#check MetricReconstruction.realizationThickeningIso

/--
info: 'MetricReconstruction.realizationThickeningIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.realizationThickeningIso

#check MetricReconstruction.persistentHomologyIso

/--
info: 'MetricReconstruction.persistentHomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistentHomologyIso

#check MetricReconstruction.corollary_6_10_vietorisRipsLt

/--
info: 'MetricReconstruction.corollary_6_10_vietorisRipsLt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.corollary_6_10_vietorisRipsLt

#check MetricReconstruction.corollary_6_10_vietorisRipsLe

/--
info: 'MetricReconstruction.corollary_6_10_vietorisRipsLe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.corollary_6_10_vietorisRipsLe

#check MetricReconstruction.corollary_6_10_cechLt

/--
info: 'MetricReconstruction.corollary_6_10_cechLt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.corollary_6_10_cechLt

#check MetricReconstruction.corollary_6_10_cechLe

/--
info: 'MetricReconstruction.corollary_6_10_cechLe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.corollary_6_10_cechLe

#check MetricReconstruction.dist_normalize_sphereMean_le

/--
info: 'MetricReconstruction.dist_normalize_sphereMean_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.dist_normalize_sphereMean_le

#check MetricReconstruction.sphereHomotopyEquiv

/--
info: 'MetricReconstruction.sphereHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.sphereHomotopyEquiv

#check MetricReconstruction.proposition_5_3_le

/--
info: 'MetricReconstruction.proposition_5_3_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.proposition_5_3_le

#check MetricReconstruction.proposition_5_3_lt

/--
info: 'MetricReconstruction.proposition_5_3_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.proposition_5_3_lt

#check MetricReconstruction.chordAngleHomeomorph

#check MetricReconstruction.proposition_5_3_chordal_le

/--
info: 'MetricReconstruction.proposition_5_3_chordal_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.proposition_5_3_chordal_le

#check MetricReconstruction.proposition_5_3_chordal_lt

/--
info: 'MetricReconstruction.proposition_5_3_chordal_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.proposition_5_3_chordal_lt

#check MetricReconstruction.proposition_5_3_subcritical_le

/--
info: 'MetricReconstruction.proposition_5_3_subcritical_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.proposition_5_3_subcritical_le

#check MetricReconstruction.proposition_5_3_through_critical_lt

/--
info: 'MetricReconstruction.proposition_5_3_through_critical_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.proposition_5_3_through_critical_lt

#check MetricReconstruction.proposition_5_3_critical

/--
info: 'MetricReconstruction.proposition_5_3_critical' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.proposition_5_3_critical

#check MetricReconstruction.proposition_5_3_subcritical_chordal_le

/--
info: 'MetricReconstruction.proposition_5_3_subcritical_chordal_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.proposition_5_3_subcritical_chordal_le

#check MetricReconstruction.proposition_5_3_through_critical_chordal_lt

/--
info: 'MetricReconstruction.proposition_5_3_through_critical_chordal_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.proposition_5_3_through_critical_chordal_lt

#check MetricReconstruction.proposition_5_3_critical_chordal

/--
info: 'MetricReconstruction.proposition_5_3_critical_chordal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.proposition_5_3_critical_chordal

#check MetricReconstruction.inradius_le_norm_sphereMean_of_not_mem_regularSimplexLaws

/--
info: 'MetricReconstruction.inradius_le_norm_sphereMean_of_not_mem_regularSimplexLaws' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.inradius_le_norm_sphereMean_of_not_mem_regularSimplexLaws

#check MetricReconstruction.norm_sq_le_inner_sphereMean_hemisphereReweight

/--
info: 'MetricReconstruction.norm_sq_le_inner_sphereMean_hemisphereReweight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.norm_sq_le_inner_sphereMean_hemisphereReweight

#check MetricReconstruction.proposition_5_3_circle_le

/--
info: 'MetricReconstruction.proposition_5_3_circle_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.proposition_5_3_circle_le

#check MetricReconstruction.proposition_5_3_circle_lt

/--
info: 'MetricReconstruction.proposition_5_3_circle_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.proposition_5_3_circle_lt

#check MetricReconstruction.proposition_5_3_circle_critical

/--
info: 'MetricReconstruction.proposition_5_3_circle_critical' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.proposition_5_3_circle_critical

#check MetricReconstruction.proposition_5_3_circle_chordal_le

/--
info: 'MetricReconstruction.proposition_5_3_circle_chordal_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.proposition_5_3_circle_chordal_le

#check MetricReconstruction.proposition_5_3_circle_chordal_lt

/--
info: 'MetricReconstruction.proposition_5_3_circle_chordal_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.proposition_5_3_circle_chordal_lt

#check MetricReconstruction.proposition_5_3_circle_chordal_critical

/--
info: 'MetricReconstruction.proposition_5_3_circle_chordal_critical' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.proposition_5_3_circle_chordal_critical

#check MetricReconstruction.image_ofSphere_mem_vietorisRipsLe_sqrt_three

/--
info: 'MetricReconstruction.image_ofSphere_mem_vietorisRipsLe_sqrt_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.image_ofSphere_mem_vietorisRipsLe_sqrt_three

#check MetricReconstruction.image_toSphere_mem_vietorisRipsLe_two_pi_div_three

/--
info: 'MetricReconstruction.image_toSphere_mem_vietorisRipsLe_two_pi_div_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.image_toSphere_mem_vietorisRipsLe_two_pi_div_three

#check MetricReconstruction.nonempty_angSphere_isometryEquiv_geoSphere

/--
info: 'MetricReconstruction.nonempty_angSphere_isometryEquiv_geoSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nonempty_angSphere_isometryEquiv_geoSphere

#check MetricReconstruction.theorem_5_4_circle

/--
info: 'MetricReconstruction.theorem_5_4_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.theorem_5_4_circle

#check MetricReconstruction.theorem_5_4_circle_chordal

/--
info: 'MetricReconstruction.theorem_5_4_circle_chordal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.theorem_5_4_circle_chordal

#check MetricReconstruction.orbitSpaceHomeomorph

/--
info: 'MetricReconstruction.orbitSpaceHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.orbitSpaceHomeomorph

#check MetricReconstruction.remark_5_5_orbitSpace

/--
info: 'MetricReconstruction.remark_5_5_orbitSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.remark_5_5_orbitSpace

#check MetricReconstruction.remark_5_5_join

/--
info: 'MetricReconstruction.remark_5_5_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.remark_5_5_join

#check MetricReconstruction.joinOrbitSpaceHomeomorph

/--
info: 'MetricReconstruction.joinOrbitSpaceHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.joinOrbitSpaceHomeomorph

#check MetricReconstruction.theorem_5_4_circle_join

/--
info: 'MetricReconstruction.theorem_5_4_circle_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.theorem_5_4_circle_join

#check MetricReconstruction.theorem_5_4_circle_chordal_join

/--
info: 'MetricReconstruction.theorem_5_4_circle_chordal_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.theorem_5_4_circle_chordal_join

#check MetricReconstruction.exists_cap

/--
info: 'MetricReconstruction.exists_cap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_cap

#check MetricReconstruction.sphereHomotopyEquivOfNeZero

/--
info: 'MetricReconstruction.sphereHomotopyEquivOfNeZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.sphereHomotopyEquivOfNeZero

#check MetricReconstruction.crushingHomotopyEquiv

/--
info: 'MetricReconstruction.crushingHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.crushingHomotopyEquiv

#check MetricReconstruction.lemma_B_1_vietorisRipsLt

/--
info: 'MetricReconstruction.lemma_B_1_vietorisRipsLt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.lemma_B_1_vietorisRipsLt

#check MetricReconstruction.lemma_B_1_vietorisRipsLe

/--
info: 'MetricReconstruction.lemma_B_1_vietorisRipsLe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.lemma_B_1_vietorisRipsLe

#check MetricReconstruction.lemma_B_1_cechLt

/--
info: 'MetricReconstruction.lemma_B_1_cechLt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.lemma_B_1_cechLt

#check MetricReconstruction.lemma_B_1_cechLe

/--
info: 'MetricReconstruction.lemma_B_1_cechLe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.lemma_B_1_cechLe

#check MetricReconstruction.segmentCrushing

#check MetricReconstruction.exampleC1Set

#check MetricReconstruction.exampleC2Set

#check MetricReconstruction.exampleC1Crushing

#check MetricReconstruction.exampleC2Crushing

#check MetricReconstruction.twoPoint_homeomorph

/--
info: 'MetricReconstruction.twoPoint_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.twoPoint_homeomorph

#check MetricReconstruction.twoPoint_contractibleSpace

/--
info: 'MetricReconstruction.twoPoint_contractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.twoPoint_contractibleSpace

#check MetricReconstruction.crushing_twoPoint

/--
info: 'MetricReconstruction.crushing_twoPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.crushing_twoPoint

#check MetricReconstruction.exampleC1Crushing_boundedSpeed

/--
info: 'MetricReconstruction.exampleC1Crushing_boundedSpeed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exampleC1Crushing_boundedSpeed

#check MetricReconstruction.exampleC2Crushing_boundedSpeed

/--
info: 'MetricReconstruction.exampleC2Crushing_boundedSpeed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exampleC2Crushing_boundedSpeed

#check MetricReconstruction.example_C_1

/--
info: 'MetricReconstruction.example_C_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.example_C_1

#check MetricReconstruction.example_C_2

/--
info: 'MetricReconstruction.example_C_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.example_C_2

#check MetricReconstruction.isClosed_skeleton

/--
info: 'MetricReconstruction.isClosed_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isClosed_skeleton

#check MetricReconstruction.not_completeSpace_of_forall_exists

/--
info: 'MetricReconstruction.not_completeSpace_of_forall_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.not_completeSpace_of_forall_exists

#check MetricReconstruction.theorem_D_1

/--
info: 'MetricReconstruction.theorem_D_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.theorem_D_1

#check MetricReconstruction.theorem_D_2

/--
info: 'MetricReconstruction.theorem_D_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.theorem_D_2

#check MetricReconstruction.isLocallyFinite_of_continuous_symm

/--
info: 'MetricReconstruction.isLocallyFinite_of_continuous_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isLocallyFinite_of_continuous_symm

#check MetricReconstruction.continuous_symm_of_isLocallyFinite

/--
info: 'MetricReconstruction.continuous_symm_of_isLocallyFinite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.continuous_symm_of_isLocallyFinite

#check MetricReconstruction.theorem_5_4_geodesic_moduli

/--
info: 'MetricReconstruction.theorem_5_4_geodesic_moduli' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.theorem_5_4_geodesic_moduli

#check MetricReconstruction.theorem_5_4_chordal_moduli

/--
info: 'MetricReconstruction.theorem_5_4_chordal_moduli' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.theorem_5_4_chordal_moduli

#check MetricReconstruction.RegularFrame.alternatingRotation_injective

/--
info: 'MetricReconstruction.RegularFrame.alternatingRotation_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.RegularFrame.alternatingRotation_injective

#check MetricReconstruction.RegularFrame.simplexModuliHomeomorph

/--
info: 'MetricReconstruction.RegularFrame.simplexModuliHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.RegularFrame.simplexModuliHomeomorph

#check MetricReconstruction.criticalDiskHomeomorph

/--
info: 'MetricReconstruction.criticalDiskHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalDiskHomeomorph

#check MetricReconstruction.theorem_5_4_geodesic

/--
info: 'MetricReconstruction.theorem_5_4_geodesic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.theorem_5_4_geodesic

#check MetricReconstruction.theorem_5_4_chordal

/--
info: 'MetricReconstruction.theorem_5_4_chordal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.theorem_5_4_chordal

#check MetricReconstruction.isConnBelow_criticalGeodesicThickening

/--
info: 'MetricReconstruction.isConnBelow_criticalGeodesicThickening' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isConnBelow_criticalGeodesicThickening

#check MetricReconstruction.circleProjectionAttachmentHomeomorph

/--
info: 'MetricReconstruction.circleProjectionAttachmentHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.circleProjectionAttachmentHomeomorph

#check MetricReconstruction.remark_5_5_circleProjectionAttachment

/--
info: 'MetricReconstruction.remark_5_5_circleProjectionAttachment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.remark_5_5_circleProjectionAttachment

#check MetricReconstruction.commutator_binaryTetrahedralSubgroup

/--
info: 'MetricReconstruction.commutator_binaryTetrahedralSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.commutator_binaryTetrahedralSubgroup

#check MetricReconstruction.binaryTetrahedralFirstHomologyAddEquiv

/--
info: 'MetricReconstruction.binaryTetrahedralFirstHomologyAddEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.binaryTetrahedralFirstHomologyAddEquiv

#check MetricReconstruction.vietorisRips_thickening_homotopyEquiv_of_correspondenceEGHDist_lt

/--
info: 'MetricReconstruction.vietorisRips_thickening_homotopyEquiv_of_correspondenceEGHDist_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRips_thickening_homotopyEquiv_of_correspondenceEGHDist_lt

#check MetricReconstruction.finiteTarget_vietorisRips_thickening_reconstruction

/--
info: 'MetricReconstruction.finiteTarget_vietorisRips_thickening_reconstruction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finiteTarget_vietorisRips_thickening_reconstruction

#check MetricReconstruction.vietorisRipsLe_interleaving_of_edistortion_le

/--
info: 'MetricReconstruction.vietorisRipsLe_interleaving_of_edistortion_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLe_interleaving_of_edistortion_le

#check MetricReconstruction.vietorisRipsLe_thickening_interleavingDist_le

/--
info: 'MetricReconstruction.vietorisRipsLe_thickening_interleavingDist_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLe_thickening_interleavingDist_le

#check MetricReconstruction.tetrahedralSpaceHomeomorph

/--
info: 'MetricReconstruction.tetrahedralSpaceHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.tetrahedralSpaceHomeomorph

#check MetricReconstruction.tetrahedralRotationQuotientFirstHomologyAddEquiv

/--
info: 'MetricReconstruction.tetrahedralRotationQuotientFirstHomologyAddEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.tetrahedralRotationQuotientFirstHomologyAddEquiv

#check MetricReconstruction.criticalGeodesicTwoSphereBinaryTetrahedralJoin

/--
info: 'MetricReconstruction.criticalGeodesicTwoSphereBinaryTetrahedralJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalGeodesicTwoSphereBinaryTetrahedralJoin

#check MetricReconstruction.criticalChordalTwoSphereBinaryTetrahedralJoin

/--
info: 'MetricReconstruction.criticalChordalTwoSphereBinaryTetrahedralJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalChordalTwoSphereBinaryTetrahedralJoin

#check MetricReconstruction.sphereJoinHomologySuccIso

/--
info: 'MetricReconstruction.sphereJoinHomologySuccIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.sphereJoinHomologySuccIso

#check MetricReconstruction.criticalGeodesicSphereHomologySuccIso

/--
info: 'MetricReconstruction.criticalGeodesicSphereHomologySuccIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalGeodesicSphereHomologySuccIso

#check MetricReconstruction.criticalChordalSphereHomologySuccIso

/--
info: 'MetricReconstruction.criticalChordalSphereHomologySuccIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalChordalSphereHomologySuccIso

#check MetricReconstruction.isZero_criticalGeodesicSphereReducedHomology

/--
info: 'MetricReconstruction.isZero_criticalGeodesicSphereReducedHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalGeodesicSphereReducedHomology

#check MetricReconstruction.isZero_criticalChordalSphereReducedHomology

/--
info: 'MetricReconstruction.isZero_criticalChordalSphereReducedHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalChordalSphereReducedHomology

#check MetricReconstruction.criticalGeodesicSphereReducedHomologyShiftIso

/--
info: 'MetricReconstruction.criticalGeodesicSphereReducedHomologyShiftIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalGeodesicSphereReducedHomologyShiftIso

#check MetricReconstruction.criticalChordalSphereReducedHomologyShiftIso

/--
info: 'MetricReconstruction.criticalChordalSphereReducedHomologyShiftIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalChordalSphereReducedHomologyShiftIso

#check MetricReconstruction.criticalGeodesicTwoSphereFourthHomologyAddEquiv

/--
info: 'MetricReconstruction.criticalGeodesicTwoSphereFourthHomologyAddEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalGeodesicTwoSphereFourthHomologyAddEquiv

#check MetricReconstruction.criticalChordalTwoSphereFourthHomologyAddEquiv

/--
info: 'MetricReconstruction.criticalChordalTwoSphereFourthHomologyAddEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalChordalTwoSphereFourthHomologyAddEquiv

#check MetricReconstruction.binaryTetrahedralThirdHomologyLinearEquiv

/--
info: 'MetricReconstruction.binaryTetrahedralThirdHomologyLinearEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.binaryTetrahedralThirdHomologyLinearEquiv

#check MetricReconstruction.isZero_binaryTetrahedralSecondHomology

/--
info: 'MetricReconstruction.isZero_binaryTetrahedralSecondHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_binaryTetrahedralSecondHomology

#check MetricReconstruction.isZero_binaryTetrahedralHomology_of_three_lt

/--
info: 'MetricReconstruction.isZero_binaryTetrahedralHomology_of_three_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_binaryTetrahedralHomology_of_three_lt

#check MetricReconstruction.criticalGeodesicTwoSphereSixthHomologyLinearEquiv

/--
info: 'MetricReconstruction.criticalGeodesicTwoSphereSixthHomologyLinearEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalGeodesicTwoSphereSixthHomologyLinearEquiv

#check MetricReconstruction.criticalChordalTwoSphereSixthHomologyLinearEquiv

/--
info: 'MetricReconstruction.criticalChordalTwoSphereSixthHomologyLinearEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalChordalTwoSphereSixthHomologyLinearEquiv

#check MetricReconstruction.isZero_criticalGeodesicTwoSphereFifthHomology

/--
info: 'MetricReconstruction.isZero_criticalGeodesicTwoSphereFifthHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalGeodesicTwoSphereFifthHomology

#check MetricReconstruction.isZero_criticalChordalTwoSphereFifthHomology

/--
info: 'MetricReconstruction.isZero_criticalChordalTwoSphereFifthHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalChordalTwoSphereFifthHomology

#check MetricReconstruction.isZero_criticalGeodesicTwoSphereHomology_of_six_lt

/--
info: 'MetricReconstruction.isZero_criticalGeodesicTwoSphereHomology_of_six_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalGeodesicTwoSphereHomology_of_six_lt

#check MetricReconstruction.isZero_criticalChordalTwoSphereHomology_of_six_lt

/--
info: 'MetricReconstruction.isZero_criticalChordalTwoSphereHomology_of_six_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalChordalTwoSphereHomology_of_six_lt

#check MetricReconstruction.isZero_rotationQuotientHomology_of_dim_lt

/--
info: 'MetricReconstruction.isZero_rotationQuotientHomology_of_dim_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientHomology_of_dim_lt

#check MetricReconstruction.isZero_criticalGeodesicSphereHomology_of_dim_lt

/--
info: 'MetricReconstruction.isZero_criticalGeodesicSphereHomology_of_dim_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalGeodesicSphereHomology_of_dim_lt

#check MetricReconstruction.isZero_criticalChordalSphereHomology_of_dim_lt

/--
info: 'MetricReconstruction.isZero_criticalChordalSphereHomology_of_dim_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalChordalSphereHomology_of_dim_lt

#check MetricReconstruction.rotationQuotientRationalHomologyIso

/--
info: 'MetricReconstruction.rotationQuotientRationalHomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientRationalHomologyIso

#check MetricReconstruction.epi_ripsDegreeZero_map

/--
info: 'MetricReconstruction.epi_ripsDegreeZero_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.epi_ripsDegreeZero_map

#check MetricReconstruction.ripsDegreeZero_alive_card

/--
info: 'MetricReconstruction.ripsDegreeZero_alive_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.ripsDegreeZero_alive_card

#check MetricReconstruction.nonempty_ripsDegreeZeroMatching_of_edistortion_le

/--
info: 'MetricReconstruction.nonempty_ripsDegreeZeroMatching_of_edistortion_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nonempty_ripsDegreeZeroMatching_of_edistortion_le

#check MetricReconstruction.corollary_6_13_degreeZero

/--
info: 'MetricReconstruction.corollary_6_13_degreeZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.corollary_6_13_degreeZero

#check MetricReconstruction.ordinaryRips_circleOrbitSample_homotopyEquiv

/--
info: 'MetricReconstruction.ordinaryRips_circleOrbitSample_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.ordinaryRips_circleOrbitSample_homotopyEquiv

#check MetricReconstruction.exists_circleOrbitSample_superset

/--
info: 'MetricReconstruction.exists_circleOrbitSample_superset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_circleOrbitSample_superset

#check MetricReconstruction.simplyConnectedSpace_criticalCircleRips

/--
info: 'MetricReconstruction.simplyConnectedSpace_criticalCircleRips' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.simplyConnectedSpace_criticalCircleRips

#check MetricReconstruction.circumradius_le_three_quarters_diam_of_small_curvature

/--
info: 'MetricReconstruction.circumradius_le_three_quarters_diam_of_small_curvature' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.circumradius_le_three_quarters_diam_of_small_curvature

#check MetricReconstruction.exists_small_circumcenter

/--
info: 'MetricReconstruction.exists_small_circumcenter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_small_circumcenter

#check MetricReconstruction.exists_common_rips_neighbor_of_small_distortion

/--
info: 'MetricReconstruction.exists_common_rips_neighbor_of_small_distortion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_common_rips_neighbor_of_small_distortion

#check MetricReconstruction.exampleC1OrdinaryRipsFirstHomology

/--
info: 'MetricReconstruction.exampleC1OrdinaryRipsFirstHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exampleC1OrdinaryRipsFirstHomology

#check MetricReconstruction.exampleC1OrdinaryRipsFirstHomology_rank

/--
info: 'MetricReconstruction.exampleC1OrdinaryRipsFirstHomology_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exampleC1OrdinaryRipsFirstHomology_rank

#check MetricReconstruction.isZero_exampleC1OrdinaryRipsHigherHomology

/--
info: 'MetricReconstruction.isZero_exampleC1OrdinaryRipsHigherHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_exampleC1OrdinaryRipsHigherHomology

#check MetricReconstruction.contractibleSpace_closedRips_of_convex

/--
info: 'MetricReconstruction.contractibleSpace_closedRips_of_convex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.contractibleSpace_closedRips_of_convex

#check MetricReconstruction.exampleC2OrdinaryRipsFirstHomology

/--
info: 'MetricReconstruction.exampleC2OrdinaryRipsFirstHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exampleC2OrdinaryRipsFirstHomology

#check MetricReconstruction.isZero_exampleC2OrdinaryRipsHigherHomology

/--
info: 'MetricReconstruction.isZero_exampleC2OrdinaryRipsHigherHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_exampleC2OrdinaryRipsHigherHomology

#check MetricReconstruction.isZero_criticalCircleRipsHomology

/--
info: 'MetricReconstruction.isZero_criticalCircleRipsHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalCircleRipsHomology

#check MetricReconstruction.isZero_rotationQuotientFirstHomology

/--
info: 'MetricReconstruction.isZero_rotationQuotientFirstHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientFirstHomology

#check MetricReconstruction.isZero_criticalGeodesicSphereHomology_shiftedFirst

/--
info: 'MetricReconstruction.isZero_criticalGeodesicSphereHomology_shiftedFirst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalGeodesicSphereHomology_shiftedFirst

#check MetricReconstruction.isZero_criticalChordalSphereHomology_shiftedFirst

/--
info: 'MetricReconstruction.isZero_criticalChordalSphereHomology_shiftedFirst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalChordalSphereHomology_shiftedFirst

#check MetricReconstruction.exampleC2OrdinaryRipsFirstHomology_rank

/--
info: 'MetricReconstruction.exampleC2OrdinaryRipsFirstHomology_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exampleC2OrdinaryRipsFirstHomology_rank

#check MetricReconstruction.ordinaryRipsMatchingH1

/--
info: 'MetricReconstruction.ordinaryRipsMatchingH1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.ordinaryRipsMatchingH1

#check MetricReconstruction.ordinaryRipsSideFaces_hZero_of_contractible

/--
info: 'MetricReconstruction.ordinaryRipsSideFaces_hZero_of_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.ordinaryRipsSideFaces_hZero_of_contractible

#check MetricReconstruction.exists_circleOrbitSample_superset_phaseZero

/--
info: 'MetricReconstruction.exists_circleOrbitSample_superset_phaseZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_circleOrbitSample_superset_phaseZero

#check MetricReconstruction.criticalCirclePairRetraction

/--
info: 'MetricReconstruction.criticalCirclePairRetraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalCirclePairRetraction

#check MetricReconstruction.circlePairInclusion

/--
info: 'MetricReconstruction.circlePairInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.circlePairInclusion

#check MetricReconstruction.criticalCirclePairRetraction_circlePairInclusion_of_le

/--
info: 'MetricReconstruction.criticalCirclePairRetraction_circlePairInclusion_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalCirclePairRetraction_circlePairInclusion_of_le

#check MetricReconstruction.criticalCirclePairRetraction_homologyMap_comp_eq_zero

/--
info: 'MetricReconstruction.criticalCirclePairRetraction_homologyMap_comp_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalCirclePairRetraction_homologyMap_comp_eq_zero

#check MetricReconstruction.span_eq_top_of_triangular_coordinates

/--
info: 'MetricReconstruction.span_eq_top_of_triangular_coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.span_eq_top_of_triangular_coordinates

#check MetricReconstruction.criticalCircleRipsSecondHomologyLinearEquiv

/--
info: 'MetricReconstruction.criticalCircleRipsSecondHomologyLinearEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalCircleRipsSecondHomologyLinearEquiv

#check MetricReconstruction.criticalCirclePhase_card

/--
info: 'MetricReconstruction.criticalCirclePhase_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalCirclePhase_card

#check MetricReconstruction.criticalCircleRipsSecondHomology_rank

/--
info: 'MetricReconstruction.criticalCircleRipsSecondHomology_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalCircleRipsSecondHomology_rank

#check MetricReconstruction.exampleC3OrdinaryRipsHomotopyEquiv

/--
info: 'MetricReconstruction.exampleC3OrdinaryRipsHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exampleC3OrdinaryRipsHomotopyEquiv

#check MetricReconstruction.rotationQuotientTopHomologyLinearEquiv

/--
info: 'MetricReconstruction.rotationQuotientTopHomologyLinearEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientTopHomologyLinearEquiv

#check MetricReconstruction.criticalGeodesicSphereTopHomologyLinearEquiv

/--
info: 'MetricReconstruction.criticalGeodesicSphereTopHomologyLinearEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalGeodesicSphereTopHomologyLinearEquiv

#check MetricReconstruction.criticalChordalSphereTopHomologyLinearEquiv

/--
info: 'MetricReconstruction.criticalChordalSphereTopHomologyLinearEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalChordalSphereTopHomologyLinearEquiv

#check MetricReconstruction.isZero_rotationQuotientSecondRationalHomology

/--
info: 'MetricReconstruction.isZero_rotationQuotientSecondRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientSecondRationalHomology

#check MetricReconstruction.isZero_criticalGeodesicSphereRationalHomology_add_three

/--
info: 'MetricReconstruction.isZero_criticalGeodesicSphereRationalHomology_add_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalGeodesicSphereRationalHomology_add_three

#check MetricReconstruction.isZero_criticalChordalSphereRationalHomology_add_three

/--
info: 'MetricReconstruction.isZero_criticalChordalSphereRationalHomology_add_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalChordalSphereRationalHomology_add_three

#check MetricReconstruction.exampleC3_not_homotopyEquiv_thickening

/--
info: 'MetricReconstruction.exampleC3_not_homotopyEquiv_thickening' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exampleC3_not_homotopyEquiv_thickening

#check MetricReconstruction.factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero

/--
info: 'MetricReconstruction.factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero

#check MetricReconstruction.factorial_nsmul_id_criticalGeodesicSphereHomology_add_three_eq_zero

/--
info: 'MetricReconstruction.factorial_nsmul_id_criticalGeodesicSphereHomology_add_three_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.factorial_nsmul_id_criticalGeodesicSphereHomology_add_three_eq_zero

#check MetricReconstruction.factorial_nsmul_id_criticalChordalSphereHomology_add_three_eq_zero

/--
info: 'MetricReconstruction.factorial_nsmul_id_criticalChordalSphereHomology_add_three_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.factorial_nsmul_id_criticalChordalSphereHomology_add_three_eq_zero

#check MetricReconstruction.mem_ball_of_isCircumcenter

/--
info: 'MetricReconstruction.mem_ball_of_isCircumcenter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.mem_ball_of_isCircumcenter

#check MetricReconstruction.exists_nested_rips_face_centers

/--
info: 'MetricReconstruction.exists_nested_rips_face_centers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_nested_rips_face_centers

#check MetricReconstruction.exists_ripsSubdivision_centerMap_sameContiguityClass

/--
info: 'MetricReconstruction.exists_ripsSubdivision_centerMap_sameContiguityClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_ripsSubdivision_centerMap_sameContiguityClass

#check MetricReconstruction.complexThickening_homotopic_of_support_union

/--
info: 'MetricReconstruction.complexThickening_homotopic_of_support_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.complexThickening_homotopic_of_support_union

#check MetricReconstruction.exists_greatest_support_ripsSubdivision

/--
info: 'MetricReconstruction.exists_greatest_support_ripsSubdivision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_greatest_support_ripsSubdivision

#check MetricReconstruction.ripsSubdivision_centerMap_homotopic

/--
info: 'MetricReconstruction.ripsSubdivision_centerMap_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.ripsSubdivision_centerMap_homotopic

#check MetricReconstruction.exists_ripsPartitionSection

/--
info: 'MetricReconstruction.exists_ripsPartitionSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_ripsPartitionSection

#check MetricReconstruction.exists_pos_homotopic_id_of_dist_lt

/--
info: 'MetricReconstruction.exists_pos_homotopic_id_of_dist_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_pos_homotopic_id_of_dist_lt

#check MetricReconstruction.finiteApprox_closedRips_thickening_reconstruction

/--
info: 'MetricReconstruction.finiteApprox_closedRips_thickening_reconstruction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finiteApprox_closedRips_thickening_reconstruction

#check MetricReconstruction.exists_vietorisRipsLe_eq_vietorisRipsLt_of_lt

/--
info: 'MetricReconstruction.exists_vietorisRipsLe_eq_vietorisRipsLt_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_vietorisRipsLe_eq_vietorisRipsLt_of_lt

#check MetricReconstruction.finite_vietorisRips_scale_cutoff

/--
info: 'MetricReconstruction.finite_vietorisRips_scale_cutoff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finite_vietorisRips_scale_cutoff

#check MetricReconstruction.finiteApprox_openClosedRips_thickening_reconstruction

/--
info: 'MetricReconstruction.finiteApprox_openClosedRips_thickening_reconstruction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finiteApprox_openClosedRips_thickening_reconstruction

#check MetricReconstruction.corollary_6_8_finiteApprox_of_ghDist

/--
info: 'MetricReconstruction.corollary_6_8_finiteApprox_of_ghDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.corollary_6_8_finiteApprox_of_ghDist

#check MetricReconstruction.exists_finiteApprox_openClosedRips_reconstruction_scale

/--
info: 'MetricReconstruction.exists_finiteApprox_openClosedRips_reconstruction_scale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_finiteApprox_openClosedRips_reconstruction_scale

#check MetricReconstruction.rotationQuotientCodimensionOne_nsmul_injective

/--
info: 'MetricReconstruction.rotationQuotientCodimensionOne_nsmul_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientCodimensionOne_nsmul_injective

#check MetricReconstruction.isZero_rotationQuotientCodimensionOneRationalHomology

/--
info: 'MetricReconstruction.isZero_rotationQuotientCodimensionOneRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientCodimensionOneRationalHomology

#check MetricReconstruction.isZero_rotationQuotientCodimensionOneHomology

/--
info: 'MetricReconstruction.isZero_rotationQuotientCodimensionOneHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientCodimensionOneHomology

#check MetricReconstruction.isZero_criticalGeodesicSphereCodimensionOneHomology

/--
info: 'MetricReconstruction.isZero_criticalGeodesicSphereCodimensionOneHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalGeodesicSphereCodimensionOneHomology

#check MetricReconstruction.isZero_criticalChordalSphereCodimensionOneHomology

/--
info: 'MetricReconstruction.isZero_criticalChordalSphereCodimensionOneHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalChordalSphereCodimensionOneHomology

#check MetricReconstruction.isZero_rotationQuotientFirstCohomology

/--
info: 'MetricReconstruction.isZero_rotationQuotientFirstCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientFirstCohomology

#check MetricReconstruction.isZero_rotationQuotientSecondCohomology

/--
info: 'MetricReconstruction.isZero_rotationQuotientSecondCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientSecondCohomology

#check MetricReconstruction.realization_homotopic_of_common_face

/--
info: 'MetricReconstruction.realization_homotopic_of_common_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.realization_homotopic_of_common_face

#check MetricReconstruction.complexThickening_homotopyEquiv_of_isOpen_singleton

/--
info: 'MetricReconstruction.complexThickening_homotopyEquiv_of_isOpen_singleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.complexThickening_homotopyEquiv_of_isOpen_singleton

#check MetricReconstruction.ripsSubdivision_centerMap_homotopic_realization

/--
info: 'MetricReconstruction.ripsSubdivision_centerMap_homotopic_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.ripsSubdivision_centerMap_homotopic_realization

#check MetricReconstruction.exists_ripsRealizationPartitionSection

/--
info: 'MetricReconstruction.exists_ripsRealizationPartitionSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_ripsRealizationPartitionSection

#check MetricReconstruction.closedRips_realization_reconstruction

/--
info: 'MetricReconstruction.closedRips_realization_reconstruction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.closedRips_realization_reconstruction

#check MetricReconstruction.discreteApprox_closedRips_thickening_reconstruction

/--
info: 'MetricReconstruction.discreteApprox_closedRips_thickening_reconstruction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.discreteApprox_closedRips_thickening_reconstruction

#check MetricReconstruction.vietorisRipsLe_thickening_interleaving_finiteNet

/--
info: 'MetricReconstruction.vietorisRipsLe_thickening_interleaving_finiteNet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLe_thickening_interleaving_finiteNet

#check MetricReconstruction.vietorisRipsLe_thickening_interleavingDist_le_of_totallyBounded

/--
info: 'MetricReconstruction.vietorisRipsLe_thickening_interleavingDist_le_of_totallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLe_thickening_interleavingDist_le_of_totallyBounded

#check MetricReconstruction.vietorisRipsLe_thickening_interleavingDist_le_ghDist

/--
info: 'MetricReconstruction.vietorisRipsLe_thickening_interleavingDist_le_ghDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLe_thickening_interleavingDist_le_ghDist

#check MetricReconstruction.finiteDimensional_range_vietorisRipsLe_thickening_map

/--
info: 'MetricReconstruction.finiteDimensional_range_vietorisRipsLe_thickening_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finiteDimensional_range_vietorisRipsLe_thickening_map

#check MetricReconstruction.persistenceRank_fourCorner

/--
info: 'MetricReconstruction.persistenceRank_fourCorner' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceRank_fourCorner

#check MetricReconstruction.persistenceRank_le_of_interleaving

/--
info: 'MetricReconstruction.persistenceRank_le_of_interleaving' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceRank_le_of_interleaving

#check MetricReconstruction.finitePersistenceMultiplicity_cast

/--
info: 'MetricReconstruction.finitePersistenceMultiplicity_cast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finitePersistenceMultiplicity_cast

#check MetricReconstruction.sum_finitePersistenceMultiplicity

/--
info: 'MetricReconstruction.sum_finitePersistenceMultiplicity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.sum_finitePersistenceMultiplicity

#check MetricReconstruction.persistenceRank_barModule

/--
info: 'MetricReconstruction.persistenceRank_barModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceRank_barModule

#check MetricReconstruction.exists_embedding_of_persistencePrefixCounts

/--
info: 'MetricReconstruction.exists_embedding_of_persistencePrefixCounts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_embedding_of_persistencePrefixCounts

#check MetricReconstruction.exists_deathPreservingEmbedding_of_persistencePrefixCounts

/--
info: 'MetricReconstruction.exists_deathPreservingEmbedding_of_persistencePrefixCounts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_deathPreservingEmbedding_of_persistencePrefixCounts

#check MetricReconstruction.exists_inducedMatching_of_injective_barModule

/--
info: 'MetricReconstruction.exists_inducedMatching_of_injective_barModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_inducedMatching_of_injective_barModule

#check MetricReconstruction.finitePersistence_splitInterval

/--
info: 'MetricReconstruction.finitePersistence_splitInterval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finitePersistence_splitInterval

#check MetricReconstruction.finitePersistence_existsBarcode

/--
info: 'MetricReconstruction.finitePersistence_existsBarcode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finitePersistence_existsBarcode

#check MetricReconstruction.vietorisRipsLeFiltration_scaleFloor

/--
info: 'MetricReconstruction.vietorisRipsLeFiltration_scaleFloor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLeFiltration_scaleFloor

#check MetricReconstruction.vietorisRipsLe_persistentHomologyIso_finiteIndex

/--
info: 'MetricReconstruction.vietorisRipsLe_persistentHomologyIso_finiteIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLe_persistentHomologyIso_finiteIndex

#check MetricReconstruction.finiteDimensional_vietorisRipsLe_thickening_homology

/--
info: 'MetricReconstruction.finiteDimensional_vietorisRipsLe_thickening_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finiteDimensional_vietorisRipsLe_thickening_homology

#check TopComb.FiniteProbability.continuous_integratePartition

/--
info: 'TopComb.FiniteProbability.continuous_integratePartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.continuous_integratePartition

#check TopComb.FiniteProbability.mem_integratePartition_support_iff

/--
info: 'TopComb.FiniteProbability.mem_integratePartition_support_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.mem_integratePartition_support_iff

#check TopComb.FiniteProbability.dist_reweight_le_of_coupling_on_support

/--
info: 'TopComb.FiniteProbability.dist_reweight_le_of_coupling_on_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.dist_reweight_le_of_coupling_on_support

#check TopComb.FiniteProbability.continuous_reweight_of_uniformVariation

/--
info: 'TopComb.FiniteProbability.continuous_reweight_of_uniformVariation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.continuous_reweight_of_uniformVariation

#check MetricReconstruction.metricApprox_openClosedRips_thickening_reconstruction

/--
info: 'MetricReconstruction.metricApprox_openClosedRips_thickening_reconstruction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.metricApprox_openClosedRips_thickening_reconstruction

#check MetricReconstruction.corollary_6_8_of_correspondenceEGHDist

/--
info: 'MetricReconstruction.corollary_6_8_of_correspondenceEGHDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.corollary_6_8_of_correspondenceEGHDist

#check MetricReconstruction.corollary_6_8_of_ghDist

/--
info: 'MetricReconstruction.corollary_6_8_of_ghDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.corollary_6_8_of_ghDist

#check MetricReconstruction.exists_openClosedRips_reconstruction_scale

/--
info: 'MetricReconstruction.exists_openClosedRips_reconstruction_scale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_openClosedRips_reconstruction_scale

#check MetricReconstruction.persistenceRank_le_of_interleaving_of_finiteRange

/--
info: 'MetricReconstruction.persistenceRank_le_of_interleaving_of_finiteRange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceRank_le_of_interleaving_of_finiteRange

#check MetricReconstruction.barModuleIso_of_alive_iff

/--
info: 'MetricReconstruction.barModuleIso_of_alive_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.barModuleIso_of_alive_iff

#check MetricReconstruction.exists_inducedMatching_of_surjective_barModule

/--
info: 'MetricReconstruction.exists_inducedMatching_of_surjective_barModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_inducedMatching_of_surjective_barModule

#check MetricReconstruction.persistencePartialMatching_of_induced

/--
info: 'MetricReconstruction.persistencePartialMatching_of_induced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistencePartialMatching_of_induced

#check MetricReconstruction.persistenceImage_existsBarcode

/--
info: 'MetricReconstruction.persistenceImage_existsBarcode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceImage_existsBarcode

#check MetricReconstruction.persistenceBar_ne_top_of_injective_barModule

/--
info: 'MetricReconstruction.persistenceBar_ne_top_of_injective_barModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceBar_ne_top_of_injective_barModule

#check MetricReconstruction.delayBarModuleNatTrans_interleaving_kernel

/--
info: 'MetricReconstruction.delayBarModuleNatTrans_interleaving_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.delayBarModuleNatTrans_interleaving_kernel

#check MetricReconstruction.delayBarModuleNatTrans_interleaving_lift

/--
info: 'MetricReconstruction.delayBarModuleNatTrans_interleaving_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.delayBarModuleNatTrans_interleaving_lift

#check MetricReconstruction.nonempty_persistencePartialMatching_of_delayedMorphism

/--
info: 'MetricReconstruction.nonempty_persistencePartialMatching_of_delayedMorphism' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nonempty_persistencePartialMatching_of_delayedMorphism

#check MetricReconstruction.nonempty_persistencePartialMatching_of_interleaving

/--
info: 'MetricReconstruction.nonempty_persistencePartialMatching_of_interleaving' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nonempty_persistencePartialMatching_of_interleaving

#check MetricReconstruction.persistenceBottleneckDistance_le_interleavingDist

/--
info: 'MetricReconstruction.persistenceBottleneckDistance_le_interleavingDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceBottleneckDistance_le_interleavingDist

#check MetricReconstruction.vietorisRipsIndexedBar_alive

/--
info: 'MetricReconstruction.vietorisRipsIndexedBar_alive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsIndexedBar_alive

#check MetricReconstruction.vietorisRipsLe_thickening_existsBarcode

/--
info: 'MetricReconstruction.vietorisRipsLe_thickening_existsBarcode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLe_thickening_existsBarcode

#check MetricReconstruction.vietorisRipsLe_thickening_existsBarcode_finiteDeaths

/--
info: 'MetricReconstruction.vietorisRipsLe_thickening_existsBarcode_finiteDeaths' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLe_thickening_existsBarcode_finiteDeaths

#check MetricReconstruction.vietorisRipsLe_thickening_bottleneckDistance_le

/--
info: 'MetricReconstruction.vietorisRipsLe_thickening_bottleneckDistance_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLe_thickening_bottleneckDistance_le

#check MetricReconstruction.corollary_6_13_finite_positiveDegree

/--
info: 'MetricReconstruction.corollary_6_13_finite_positiveDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.corollary_6_13_finite_positiveDegree

#check MetricReconstruction.exists_pos_sectionalCurvatureLE_of_compactSpace

/--
info: 'MetricReconstruction.exists_pos_sectionalCurvatureLE_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_pos_sectionalCurvatureLE_of_compactSpace

#check MetricReconstruction.existsUnique_isMetricSegment_of_isNormalDomain

/--
info: 'MetricReconstruction.existsUnique_isMetricSegment_of_isNormalDomain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.existsUnique_isMetricSegment_of_isNormalDomain

#check MetricReconstruction.geodesicallyConvex_ball_of_uniform_normalRadius

/--
info: 'MetricReconstruction.geodesicallyConvex_ball_of_uniform_normalRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.geodesicallyConvex_ball_of_uniform_normalRadius

#check MetricReconstruction.convexityRadius_pos_of_compactSpace_of_sectionalCurvatureLE

/--
info: 'MetricReconstruction.convexityRadius_pos_of_compactSpace_of_sectionalCurvatureLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.convexityRadius_pos_of_compactSpace_of_sectionalCurvatureLE

#check MetricReconstruction.convexityRadius_pos_of_compactSpace

/--
info: 'MetricReconstruction.convexityRadius_pos_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.convexityRadius_pos_of_compactSpace

#check MetricReconstruction.exists_openClosedRips_reconstruction_scale_of_compactSpace

/--
info: 'MetricReconstruction.exists_openClosedRips_reconstruction_scale_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_openClosedRips_reconstruction_scale_of_compactSpace

#check MetricReconstruction.exists_openClosedRips_reconstruction_scale_ghDist_of_compactSpace

/--
info: 'MetricReconstruction.exists_openClosedRips_reconstruction_scale_ghDist_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_openClosedRips_reconstruction_scale_ghDist_of_compactSpace

#check MetricReconstruction.exists_karcherReconstruction_scale_of_compactSpace

/--
info: 'MetricReconstruction.exists_karcherReconstruction_scale_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_karcherReconstruction_scale_of_compactSpace

#check MetricReconstruction.vietorisRipsLe_realization_thickening_interleaving

/--
info: 'MetricReconstruction.vietorisRipsLe_realization_thickening_interleaving' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLe_realization_thickening_interleaving

#check MetricReconstruction.vietorisRipsLe_realization_thickening_interleavingDist_eq_zero

/--
info: 'MetricReconstruction.vietorisRipsLe_realization_thickening_interleavingDist_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLe_realization_thickening_interleavingDist_eq_zero

#check MetricReconstruction.vietorisRipsLe_realization_interleavingDist_le

/--
info: 'MetricReconstruction.vietorisRipsLe_realization_interleavingDist_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLe_realization_interleavingDist_le

#check MetricReconstruction.vietorisRipsLe_thickening_interleavingDist_le_of_metricSpace

/--
info: 'MetricReconstruction.vietorisRipsLe_thickening_interleavingDist_le_of_metricSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLe_thickening_interleavingDist_le_of_metricSpace

#check MetricReconstruction.persistenceShiftImageInterleaving

/--
info: 'MetricReconstruction.persistenceShiftImageInterleaving' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceShiftImageInterleaving

#check MetricReconstruction.persistenceRank_shiftImage

/--
info: 'MetricReconstruction.persistenceRank_shiftImage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceRank_shiftImage

#check MetricReconstruction.IsQTamePersistenceModule.fourCorner

/--
info: 'MetricReconstruction.IsQTamePersistenceModule.fourCorner' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.IsQTamePersistenceModule.fourCorner

#check MetricReconstruction.persistenceRectangleCount_cast

/--
info: 'MetricReconstruction.persistenceRectangleCount_cast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceRectangleCount_cast

#check MetricReconstruction.persistenceRectangleCount_add_birth

/--
info: 'MetricReconstruction.persistenceRectangleCount_add_birth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceRectangleCount_add_birth

#check MetricReconstruction.persistenceRectangleCount_add_death

/--
info: 'MetricReconstruction.persistenceRectangleCount_add_death' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceRectangleCount_add_death

#check MetricReconstruction.persistenceRectangleCount_eq_finrank_sub

/--
info: 'MetricReconstruction.persistenceRectangleCount_eq_finrank_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceRectangleCount_eq_finrank_sub

#check MetricReconstruction.persistenceRectangleCount_le_of_interleaving

/--
info: 'MetricReconstruction.persistenceRectangleCount_le_of_interleaving' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceRectangleCount_le_of_interleaving

#check MetricReconstruction.isQTame_vietorisRipsLe_thickening

/--
info: 'MetricReconstruction.isQTame_vietorisRipsLe_thickening' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isQTame_vietorisRipsLe_thickening

#check MetricReconstruction.isZero_closedRipsThickeningPersistence_of_diam_le

/--
info: 'MetricReconstruction.isZero_closedRipsThickeningPersistence_of_diam_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_closedRipsThickeningPersistence_of_diam_le

#check MetricReconstruction.closedRipsThickeningPersistence_rectangleCount_le

/--
info: 'MetricReconstruction.closedRipsThickeningPersistence_rectangleCount_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.closedRipsThickeningPersistence_rectangleCount_le

#check MetricReconstruction.exists_karcherBallCover_reconstruction_scale_of_compactSpace

/--
info: 'MetricReconstruction.exists_karcherBallCover_reconstruction_scale_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_karcherBallCover_reconstruction_scale_of_compactSpace

#check MetricReconstruction.exists_openClosed_karcherReconstruction_scale_of_compactSpace

/--
info: 'MetricReconstruction.exists_openClosed_karcherReconstruction_scale_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_openClosed_karcherReconstruction_scale_of_compactSpace

#check MetricReconstruction.vietorisRipsLtThickeningFunctor

/--
info: 'MetricReconstruction.vietorisRipsLtThickeningFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLtThickeningFunctor

#check MetricReconstruction.vietorisRipsLtThickeningFunctor_zero_isEmpty

/--
info: 'MetricReconstruction.vietorisRipsLtThickeningFunctor_zero_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLtThickeningFunctor_zero_isEmpty

#check MetricReconstruction.vietorisRipsLtLe_thickening_interleaving

/--
info: 'MetricReconstruction.vietorisRipsLtLe_thickening_interleaving' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLtLe_thickening_interleaving

#check MetricReconstruction.vietorisRipsLtLe_thickening_interleavingDist_eq_zero

/--
info: 'MetricReconstruction.vietorisRipsLtLe_thickening_interleavingDist_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLtLe_thickening_interleavingDist_eq_zero

#check MetricReconstruction.finiteDimensional_range_vietorisRipsLt_thickening_map

/--
info: 'MetricReconstruction.finiteDimensional_range_vietorisRipsLt_thickening_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finiteDimensional_range_vietorisRipsLt_thickening_map

#check MetricReconstruction.vietorisRipsLt_thickening_interleavingDist_le_of_metricSpace

/--
info: 'MetricReconstruction.vietorisRipsLt_thickening_interleavingDist_le_of_metricSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLt_thickening_interleavingDist_le_of_metricSpace

#check MetricReconstruction.finite_ripsComponents_of_totallyBounded

/--
info: 'MetricReconstruction.finite_ripsComponents_of_totallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finite_ripsComponents_of_totallyBounded

#check MetricReconstruction.ripsComponentsEquivZerothHomotopy

/--
info: 'MetricReconstruction.ripsComponentsEquivZerothHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.ripsComponentsEquivZerothHomotopy

#check MetricReconstruction.ripsComponentCount_eq_bettiNumber_of_pos

/--
info: 'MetricReconstruction.ripsComponentCount_eq_bettiNumber_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.ripsComponentCount_eq_bettiNumber_of_pos

#check MetricReconstruction.epi_ripsDegreeZero_map_general

/--
info: 'MetricReconstruction.epi_ripsDegreeZero_map_general' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.epi_ripsDegreeZero_map_general

#check MetricReconstruction.ripsPositiveDeathTime_eq_ripsDeathTime

/--
info: 'MetricReconstruction.ripsPositiveDeathTime_eq_ripsDeathTime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.ripsPositiveDeathTime_eq_ripsDeathTime

#check MetricReconstruction.ripsPositiveDeathTime_le_iff_of_compact

/--
info: 'MetricReconstruction.ripsPositiveDeathTime_le_iff_of_compact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.ripsPositiveDeathTime_le_iff_of_compact

#check MetricReconstruction.ripsPositiveDeathBar_alive_card_eq_bettiNumber_of_compact

/--
info: 'MetricReconstruction.ripsPositiveDeathBar_alive_card_eq_bettiNumber_of_compact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.ripsPositiveDeathBar_alive_card_eq_bettiNumber_of_compact

#check MetricReconstruction.exists_ripsPositiveDeathBar_alive_card_eq_bettiNumber_right

/--
info: 'MetricReconstruction.exists_ripsPositiveDeathBar_alive_card_eq_bettiNumber_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_ripsPositiveDeathBar_alive_card_eq_bettiNumber_right

#check MetricReconstruction.ripsDegreeZero_persistenceRank_eq_alive_card_of_compact

/--
info: 'MetricReconstruction.ripsDegreeZero_persistenceRank_eq_alive_card_of_compact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.ripsDegreeZero_persistenceRank_eq_alive_card_of_compact

#check MetricReconstruction.exists_ripsDegreeZero_persistenceRank_eq_alive_card_right

/--
info: 'MetricReconstruction.exists_ripsDegreeZero_persistenceRank_eq_alive_card_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_ripsDegreeZero_persistenceRank_eq_alive_card_right

#check MetricReconstruction.ripsPositiveDeathTime_bounds_of_edistortion_le

/--
info: 'MetricReconstruction.ripsPositiveDeathTime_bounds_of_edistortion_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.ripsPositiveDeathTime_bounds_of_edistortion_le

#check MetricReconstruction.nonempty_ripsPositiveDeathMatching_of_edistortion_le

/--
info: 'MetricReconstruction.nonempty_ripsPositiveDeathMatching_of_edistortion_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nonempty_ripsPositiveDeathMatching_of_edistortion_le

#check MetricReconstruction.corollary_6_13_degreeZero_totallyBounded

/--
info: 'MetricReconstruction.corollary_6_13_degreeZero_totallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.corollary_6_13_degreeZero_totallyBounded

#check MetricReconstruction.corollary_6_13_degreeZero_compact

/--
info: 'MetricReconstruction.corollary_6_13_degreeZero_compact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.corollary_6_13_degreeZero_compact

#check MetricReconstruction.persistenceUniformGridInterleaving

/--
info: 'MetricReconstruction.persistenceUniformGridInterleaving' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceUniformGridInterleaving

#check MetricReconstruction.IsQTamePersistenceModule.exists_interleaving_finiteBarcode

/--
info: 'MetricReconstruction.IsQTamePersistenceModule.exists_interleaving_finiteBarcode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.IsQTamePersistenceModule.exists_interleaving_finiteBarcode

#check MetricReconstruction.persistenceBottleneckDistance_le_of_finite_approximants

/--
info: 'MetricReconstruction.persistenceBottleneckDistance_le_of_finite_approximants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceBottleneckDistance_le_of_finite_approximants

#check MetricReconstruction.exists_finite_approximants_bottleneckDistance_le_of_qTame

/--
info: 'MetricReconstruction.exists_finite_approximants_bottleneckDistance_le_of_qTame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_finite_approximants_bottleneckDistance_le_of_qTame

#check MetricReconstruction.isQTame_vietorisRipsLt_thickening

/--
info: 'MetricReconstruction.isQTame_vietorisRipsLt_thickening' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isQTame_vietorisRipsLt_thickening

#check MetricReconstruction.isZero_openRipsThickeningPersistence_of_diam_lt

/--
info: 'MetricReconstruction.isZero_openRipsThickeningPersistence_of_diam_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_openRipsThickeningPersistence_of_diam_lt

#check MetricReconstruction.closedRipsThickeningPersistence_exists_interleaving_finiteBarcode

/--
info: 'MetricReconstruction.closedRipsThickeningPersistence_exists_interleaving_finiteBarcode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.closedRipsThickeningPersistence_exists_interleaving_finiteBarcode

#check MetricReconstruction.openRipsThickeningPersistence_exists_interleaving_finiteBarcode

/--
info: 'MetricReconstruction.openRipsThickeningPersistence_exists_interleaving_finiteBarcode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.openRipsThickeningPersistence_exists_interleaving_finiteBarcode

#check MetricReconstruction.closedRipsThickeningPersistence_finite_approximants_bottleneckDistance_le

/--
info: 'MetricReconstruction.closedRipsThickeningPersistence_finite_approximants_bottleneckDistance_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.closedRipsThickeningPersistence_finite_approximants_bottleneckDistance_le

#check MetricReconstruction.openRipsThickeningPersistence_finite_approximants_bottleneckDistance_le

/--
info: 'MetricReconstruction.openRipsThickeningPersistence_finite_approximants_bottleneckDistance_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.openRipsThickeningPersistence_finite_approximants_bottleneckDistance_le

#check MetricReconstruction.isZero_spinFieldHomology_high

/--
info: 'MetricReconstruction.isZero_spinFieldHomology_high' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_spinFieldHomology_high

#check MetricReconstruction.isZero_spinCodimensionTwoHomology

/--
info: 'MetricReconstruction.isZero_spinCodimensionTwoHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_spinCodimensionTwoHomology

#check MetricReconstruction.factorial_nsmul_id_rotationQuotientCodimensionTwoHomology_eq_zero

/--
info: 'MetricReconstruction.factorial_nsmul_id_rotationQuotientCodimensionTwoHomology_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.factorial_nsmul_id_rotationQuotientCodimensionTwoHomology_eq_zero

#check MetricReconstruction.isZero_rotationQuotientCodimensionTwoRationalHomology

/--
info: 'MetricReconstruction.isZero_rotationQuotientCodimensionTwoRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientCodimensionTwoRationalHomology

#check MetricReconstruction.factorial_nsmul_id_criticalGeodesicSphereCodimensionTwoHomology_eq_zero

/--
info: 'MetricReconstruction.factorial_nsmul_id_criticalGeodesicSphereCodimensionTwoHomology_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.factorial_nsmul_id_criticalGeodesicSphereCodimensionTwoHomology_eq_zero

#check MetricReconstruction.factorial_nsmul_id_criticalChordalSphereCodimensionTwoHomology_eq_zero

/--
info: 'MetricReconstruction.factorial_nsmul_id_criticalChordalSphereCodimensionTwoHomology_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.factorial_nsmul_id_criticalChordalSphereCodimensionTwoHomology_eq_zero

#check MetricReconstruction.isZero_criticalGeodesicSphereCodimensionTwoRationalHomology

/--
info: 'MetricReconstruction.isZero_criticalGeodesicSphereCodimensionTwoRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalGeodesicSphereCodimensionTwoRationalHomology

#check MetricReconstruction.isZero_criticalChordalSphereCodimensionTwoRationalHomology

/--
info: 'MetricReconstruction.isZero_criticalChordalSphereCodimensionTwoRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalChordalSphereCodimensionTwoRationalHomology

#check MetricReconstruction.finrank_rotationQuotientThreeRationalHomology_three

/--
info: 'MetricReconstruction.finrank_rotationQuotientThreeRationalHomology_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientThreeRationalHomology_three

#check MetricReconstruction.finrank_criticalGeodesicThreeSphereRationalHomology_seven

/--
info: 'MetricReconstruction.finrank_criticalGeodesicThreeSphereRationalHomology_seven' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalGeodesicThreeSphereRationalHomology_seven

#check MetricReconstruction.finrank_criticalChordalThreeSphereRationalHomology_seven

/--
info: 'MetricReconstruction.finrank_criticalChordalThreeSphereRationalHomology_seven' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalChordalThreeSphereRationalHomology_seven

#check MetricReconstruction.isZero_spinFive_fieldHomology_of_notMem

/--
info: 'MetricReconstruction.isZero_spinFive_fieldHomology_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_spinFive_fieldHomology_of_notMem

#check MetricReconstruction.isZero_rotationQuotientFourRationalHomology_of_notMem

/--
info: 'MetricReconstruction.isZero_rotationQuotientFourRationalHomology_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientFourRationalHomology_of_notMem

#check MetricReconstruction.isZero_criticalGeodesicFourSphereRationalHomology_of_notMem

/--
info: 'MetricReconstruction.isZero_criticalGeodesicFourSphereRationalHomology_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalGeodesicFourSphereRationalHomology_of_notMem

#check MetricReconstruction.isZero_criticalChordalFourSphereRationalHomology_of_notMem

/--
info: 'MetricReconstruction.isZero_criticalChordalFourSphereRationalHomology_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalChordalFourSphereRationalHomology_of_notMem

#check MetricReconstruction.finrank_rotationQuotientFourRationalHomology_three_eq

/--
info: 'MetricReconstruction.finrank_rotationQuotientFourRationalHomology_three_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientFourRationalHomology_three_eq

#check MetricReconstruction.finrank_rotationQuotientFourRationalHomology_seven_eq

/--
info: 'MetricReconstruction.finrank_rotationQuotientFourRationalHomology_seven_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientFourRationalHomology_seven_eq

#check MetricReconstruction.rotationQuotientCodimensionOneZModLinearEquivKerNsmul

/--
info: 'MetricReconstruction.rotationQuotientCodimensionOneZModLinearEquivKerNsmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientCodimensionOneZModLinearEquivKerNsmul

#check MetricReconstruction.rotationQuotientCodimensionOneFactorialZModLinearEquiv

/--
info: 'MetricReconstruction.rotationQuotientCodimensionOneFactorialZModLinearEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientCodimensionOneFactorialZModLinearEquiv

#check MetricReconstruction.isZero_rotationQuotientCodimensionTwoHomology_iff_forall_prime

/--
info: 'MetricReconstruction.isZero_rotationQuotientCodimensionTwoHomology_iff_forall_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientCodimensionTwoHomology_iff_forall_prime

#check MetricReconstruction.toThickening_openRips_isWeakHomotopyEquivalence

/--
info: 'MetricReconstruction.toThickening_openRips_isWeakHomotopyEquivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_openRips_isWeakHomotopyEquivalence

#check MetricReconstruction.openRipsRealizationPersistentHomologyIso

/--
info: 'MetricReconstruction.openRipsRealizationPersistentHomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.openRipsRealizationPersistentHomologyIso

#check MetricReconstruction.vietorisRipsLt_thickening_existsRightClosedBarcode_finiteDeaths

/--
info: 'MetricReconstruction.vietorisRipsLt_thickening_existsRightClosedBarcode_finiteDeaths' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLt_thickening_existsRightClosedBarcode_finiteDeaths

#check MetricReconstruction.vietorisRipsLt_thickening_bottleneckDistance_le

/--
info: 'MetricReconstruction.vietorisRipsLt_thickening_bottleneckDistance_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLt_thickening_bottleneckDistance_le

#check MetricReconstruction.corollary_6_13_finite_open_positiveDegree

/--
info: 'MetricReconstruction.corollary_6_13_finite_open_positiveDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.corollary_6_13_finite_open_positiveDegree

#check MetricReconstruction.exists_count_eq_persistencePointMultiplicity

/--
info: 'MetricReconstruction.exists_count_eq_persistencePointMultiplicity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_count_eq_persistencePointMultiplicity

#check MetricReconstruction.sum_persistencePointMultiplicity_le_count

/--
info: 'MetricReconstruction.sum_persistencePointMultiplicity_le_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.sum_persistencePointMultiplicity_le_count

#check MetricReconstruction.finite_persistenceInteriorDiagramLabels_in_window

/--
info: 'MetricReconstruction.finite_persistenceInteriorDiagramLabels_in_window' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finite_persistenceInteriorDiagramLabels_in_window

#check MetricReconstruction.PersistenceDiagramRectangle.exists_pos_persistencePointMultiplicity_of_count_pos

/--
info: 'MetricReconstruction.PersistenceDiagramRectangle.exists_pos_persistencePointMultiplicity_of_count_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PersistenceDiagramRectangle.exists_pos_persistencePointMultiplicity_of_count_pos

#check MetricReconstruction.persistenceInteriorDiagramBar_locallyFinite

/--
info: 'MetricReconstruction.persistenceInteriorDiagramBar_locallyFinite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceInteriorDiagramBar_locallyFinite

#check MetricReconstruction.nonempty_persistencePartialMatching_of_hall

/--
info: 'MetricReconstruction.nonempty_persistencePartialMatching_of_hall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nonempty_persistencePartialMatching_of_hall

#check MetricReconstruction.nonempty_persistencePartialMatching_of_finite_choices

/--
info: 'MetricReconstruction.nonempty_persistencePartialMatching_of_finite_choices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nonempty_persistencePartialMatching_of_finite_choices

#check MetricReconstruction.nonempty_persistencePartialMatching_of_finite_restrictions

/--
info: 'MetricReconstruction.nonempty_persistencePartialMatching_of_finite_restrictions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nonempty_persistencePartialMatching_of_finite_restrictions

#check MetricReconstruction.nonempty_persistencePartialMatching_of_larger_shifts

/--
info: 'MetricReconstruction.nonempty_persistencePartialMatching_of_larger_shifts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nonempty_persistencePartialMatching_of_larger_shifts

#check MetricReconstruction.nonempty_persistencePartialMatching_iff_bottleneckDistance_le

/--
info: 'MetricReconstruction.nonempty_persistencePartialMatching_iff_bottleneckDistance_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nonempty_persistencePartialMatching_iff_bottleneckDistance_le

#check MetricReconstruction.PersistenceDiagramRectangle.finite_pointSupport

/--
info: 'MetricReconstruction.PersistenceDiagramRectangle.finite_pointSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PersistenceDiagramRectangle.finite_pointSupport

#check MetricReconstruction.PersistenceDiagramRectangle.count_eq_sum_persistencePointMultiplicity

/--
info: 'MetricReconstruction.PersistenceDiagramRectangle.count_eq_sum_persistencePointMultiplicity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PersistenceDiagramRectangle.count_eq_sum_persistencePointMultiplicity

#check MetricReconstruction.persistenceBottleneckDistance_triangle

/--
info: 'MetricReconstruction.persistenceBottleneckDistance_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceBottleneckDistance_triangle

#check MetricReconstruction.persistenceBottleneckDistance_le_of_approximations

/--
info: 'MetricReconstruction.persistenceBottleneckDistance_le_of_approximations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceBottleneckDistance_le_of_approximations

#check MetricReconstruction.nonempty_rotationQuotientRationalHomology_threeIso

/--
info: 'MetricReconstruction.nonempty_rotationQuotientRationalHomology_threeIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nonempty_rotationQuotientRationalHomology_threeIso

#check MetricReconstruction.finrank_rotationQuotientRationalHomology_three_pos

/--
info: 'MetricReconstruction.finrank_rotationQuotientRationalHomology_three_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientRationalHomology_three_pos

#check MetricReconstruction.finrank_criticalGeodesicSphereRationalHomology_add_four_pos

/--
info: 'MetricReconstruction.finrank_criticalGeodesicSphereRationalHomology_add_four_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalGeodesicSphereRationalHomology_add_four_pos

#check MetricReconstruction.finrank_criticalChordalSphereRationalHomology_add_four_pos

/--
info: 'MetricReconstruction.finrank_criticalChordalSphereRationalHomology_add_four_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalChordalSphereRationalHomology_add_four_pos

#check TopComb.bijective_dualityMap_of_directed_open_cover

/--
info: 'TopComb.bijective_dualityMap_of_directed_open_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_dualityMap_of_directed_open_cover

#check MetricReconstruction.finrank_rotationQuotientFourRationalHomology

/--
info: 'MetricReconstruction.finrank_rotationQuotientFourRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientFourRationalHomology

#check MetricReconstruction.finrank_criticalGeodesicFourSphereRationalHomology

/--
info: 'MetricReconstruction.finrank_criticalGeodesicFourSphereRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalGeodesicFourSphereRationalHomology

#check MetricReconstruction.finrank_criticalChordalFourSphereRationalHomology

/--
info: 'MetricReconstruction.finrank_criticalChordalFourSphereRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalChordalFourSphereRationalHomology

#check MetricReconstruction.finrank_rotationQuotientRationalHomology_three

/--
info: 'MetricReconstruction.finrank_rotationQuotientRationalHomology_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientRationalHomology_three

#check MetricReconstruction.isZero_rotationQuotientCodimensionTwoHomology_iff_forall_prime_field

/--
info: 'MetricReconstruction.isZero_rotationQuotientCodimensionTwoHomology_iff_forall_prime_field' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientCodimensionTwoHomology_iff_forall_prime_field

#check MetricReconstruction.isZero_rotationQuotientCodimensionOneZModHomology_of_coprime

/--
info: 'MetricReconstruction.isZero_rotationQuotientCodimensionOneZModHomology_of_coprime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientCodimensionOneZModHomology_of_coprime

#check MetricReconstruction.isZero_rotationQuotientCodimensionOnePrimeFieldHomology_of_lt

/--
info: 'MetricReconstruction.isZero_rotationQuotientCodimensionOnePrimeFieldHomology_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientCodimensionOnePrimeFieldHomology_of_lt

#check MetricReconstruction.toThickening_isWeakHomotopyEquivalence_of_open_face_cover

/--
info: 'MetricReconstruction.toThickening_isWeakHomotopyEquivalence_of_open_face_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_isWeakHomotopyEquivalence_of_open_face_cover

#check MetricReconstruction.locallyContractibleSpace_thickening_of_open_face_cover

/--
info: 'MetricReconstruction.locallyContractibleSpace_thickening_of_open_face_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.locallyContractibleSpace_thickening_of_open_face_cover

#check MetricReconstruction.toThickening_openCech_isWeakHomotopyEquivalence

/--
info: 'MetricReconstruction.toThickening_openCech_isWeakHomotopyEquivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_openCech_isWeakHomotopyEquivalence

#check MetricReconstruction.openCechRealizationPersistentHomologyIso

/--
info: 'MetricReconstruction.openCechRealizationPersistentHomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.openCechRealizationPersistentHomologyIso

#check MetricReconstruction.cwType_compactRiemannianSpace

/--
info: 'MetricReconstruction.cwType_compactRiemannianSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cwType_compactRiemannianSpace

#check MetricReconstruction.corollary_6_8_openRealization_of_correspondenceEGHDist

/--
info: 'MetricReconstruction.corollary_6_8_openRealization_of_correspondenceEGHDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.corollary_6_8_openRealization_of_correspondenceEGHDist

#check MetricReconstruction.exists_openRips_realization_reconstruction_scale_of_compactSpace

/--
info: 'MetricReconstruction.exists_openRips_realization_reconstruction_scale_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_openRips_realization_reconstruction_scale_of_compactSpace

#check MetricReconstruction.exists_openBarycentric_homotopyEquiv_scale_of_compactSpace

/--
info: 'MetricReconstruction.exists_openBarycentric_homotopyEquiv_scale_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_openBarycentric_homotopyEquiv_scale_of_compactSpace

#check MetricReconstruction.IsQTamePersistenceModule.padAtZero

/--
info: 'MetricReconstruction.IsQTamePersistenceModule.padAtZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.IsQTamePersistenceModule.padAtZero

#check MetricReconstruction.persistenceRank_padAtZero_add_one

/--
info: 'MetricReconstruction.persistenceRank_padAtZero_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceRank_padAtZero_add_one

#check MetricReconstruction.persistencePadAtZeroInterleaving

/--
info: 'MetricReconstruction.persistencePadAtZeroInterleaving' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistencePadAtZeroInterleaving

#check MetricReconstruction.PersistenceDiagramRectangle.isLeast_persistenceFinitePointMultiplicity_birth_zero

/--
info: 'MetricReconstruction.PersistenceDiagramRectangle.isLeast_persistenceFinitePointMultiplicity_birth_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PersistenceDiagramRectangle.isLeast_persistenceFinitePointMultiplicity_birth_zero

#check MetricReconstruction.persistenceFiniteDiagramBar_locallyFinite

/--
info: 'MetricReconstruction.persistenceFiniteDiagramBar_locallyFinite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceFiniteDiagramBar_locallyFinite

#check MetricReconstruction.persistenceFiniteDiagramMatching_of_padAtZero

/--
info: 'MetricReconstruction.persistenceFiniteDiagramMatching_of_padAtZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceFiniteDiagramMatching_of_padAtZero

#check MetricReconstruction.PersistenceDiagramRectangle.count_eq_card_persistenceFiniteDiagramLabels

/--
info: 'MetricReconstruction.PersistenceDiagramRectangle.count_eq_card_persistenceFiniteDiagramLabels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PersistenceDiagramRectangle.count_eq_card_persistenceFiniteDiagramLabels

#check MetricReconstruction.PersistenceDiagramRectangle.countFromZero_eq_card_persistenceFiniteDiagramLabels

/--
info: 'MetricReconstruction.PersistenceDiagramRectangle.countFromZero_eq_card_persistenceFiniteDiagramLabels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PersistenceDiagramRectangle.countFromZero_eq_card_persistenceFiniteDiagramLabels

#check MetricReconstruction.IsQTamePersistenceModule.exists_persistenceRank_eq_essentialRank

/--
info: 'MetricReconstruction.IsQTamePersistenceModule.exists_persistenceRank_eq_essentialRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.IsQTamePersistenceModule.exists_persistenceRank_eq_essentialRank

#check MetricReconstruction.card_persistenceEssentialLabels_le

/--
info: 'MetricReconstruction.card_persistenceEssentialLabels_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.card_persistenceEssentialLabels_le

#check MetricReconstruction.card_persistenceEssentialLabels_eq

/--
info: 'MetricReconstruction.card_persistenceEssentialLabels_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.card_persistenceEssentialLabels_eq

#check MetricReconstruction.isEmpty_persistenceEssentialLabel_of_eventually_isZero

/--
info: 'MetricReconstruction.isEmpty_persistenceEssentialLabel_of_eventually_isZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isEmpty_persistenceEssentialLabel_of_eventually_isZero

#check MetricReconstruction.nonempty_persistenceEssentialMatching_of_interleaving

/--
info: 'MetricReconstruction.nonempty_persistenceEssentialMatching_of_interleaving' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nonempty_persistenceEssentialMatching_of_interleaving

#check MetricReconstruction.persistenceEssentialBottleneckDistance_le_interleavingDist

/--
info: 'MetricReconstruction.persistenceEssentialBottleneckDistance_le_interleavingDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceEssentialBottleneckDistance_le_interleavingDist

#check MetricReconstruction.persistenceShiftImageGridCell_count_eq_natCard

/--
info: 'MetricReconstruction.persistenceShiftImageGridCell_count_eq_natCard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceShiftImageGridCell_count_eq_natCard

#check MetricReconstruction.exists_persistenceDiagramGridClean_lt

/--
info: 'MetricReconstruction.exists_persistenceDiagramGridClean_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_persistenceDiagramGridClean_lt

#check MetricReconstruction.nonempty_persistencePartialMatching_interiorDiagram_gridBarcode

/--
info: 'MetricReconstruction.nonempty_persistencePartialMatching_interiorDiagram_gridBarcode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nonempty_persistencePartialMatching_interiorDiagram_gridBarcode

#check MetricReconstruction.nonempty_persistenceFiniteDiagramMatching_of_interleaving

/--
info: 'MetricReconstruction.nonempty_persistenceFiniteDiagramMatching_of_interleaving' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nonempty_persistenceFiniteDiagramMatching_of_interleaving

#check MetricReconstruction.persistenceFiniteDiagramBottleneckDistance_le_interleavingDist

/--
info: 'MetricReconstruction.persistenceFiniteDiagramBottleneckDistance_le_interleavingDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceFiniteDiagramBottleneckDistance_le_interleavingDist

#check MetricReconstruction.IsQTamePersistenceModule.truncateAt

/--
info: 'MetricReconstruction.IsQTamePersistenceModule.truncateAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.IsQTamePersistenceModule.truncateAt

#check MetricReconstruction.persistenceTruncateAtInterleaving

/--
info: 'MetricReconstruction.persistenceTruncateAtInterleaving' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceTruncateAtInterleaving

#check MetricReconstruction.persistenceFiniteDiagramLabelTruncateAtEquiv

/--
info: 'MetricReconstruction.persistenceFiniteDiagramLabelTruncateAtEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceFiniteDiagramLabelTruncateAtEquiv

#check MetricReconstruction.persistenceFiniteDiagramLabelTruncateAtEquiv_bar

/--
info: 'MetricReconstruction.persistenceFiniteDiagramLabelTruncateAtEquiv_bar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceFiniteDiagramLabelTruncateAtEquiv_bar

#check MetricReconstruction.persistenceDiagramBar_locallyFinite

/--
info: 'MetricReconstruction.persistenceDiagramBar_locallyFinite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceDiagramBar_locallyFinite

#check MetricReconstruction.persistenceDiagramBottleneckDistance_eq_max

/--
info: 'MetricReconstruction.persistenceDiagramBottleneckDistance_eq_max' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceDiagramBottleneckDistance_eq_max

#check MetricReconstruction.nonempty_persistenceFiniteDiagramMatching_of_qTame_interleaving

/--
info: 'MetricReconstruction.nonempty_persistenceFiniteDiagramMatching_of_qTame_interleaving' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nonempty_persistenceFiniteDiagramMatching_of_qTame_interleaving

#check MetricReconstruction.nonempty_persistenceDiagramMatching_of_qTame_interleaving

/--
info: 'MetricReconstruction.nonempty_persistenceDiagramMatching_of_qTame_interleaving' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nonempty_persistenceDiagramMatching_of_qTame_interleaving

#check MetricReconstruction.persistenceDiagramBottleneckDistance_le_interleavingDist

/--
info: 'MetricReconstruction.persistenceDiagramBottleneckDistance_le_interleavingDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceDiagramBottleneckDistance_le_interleavingDist

#check MetricReconstruction.corollary_6_13_closed_totallyBounded

/--
info: 'MetricReconstruction.corollary_6_13_closed_totallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.corollary_6_13_closed_totallyBounded

#check MetricReconstruction.corollary_6_13_open_totallyBounded

/--
info: 'MetricReconstruction.corollary_6_13_open_totallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.corollary_6_13_open_totallyBounded

#check MetricReconstruction.nonempty_openClosedRipsDiagramMatching_zero

/--
info: 'MetricReconstruction.nonempty_openClosedRipsDiagramMatching_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nonempty_openClosedRipsDiagramMatching_zero

#check MetricReconstruction.nonempty_persistencePartialMatching_of_interleaving_with_essential

/--
info: 'MetricReconstruction.nonempty_persistencePartialMatching_of_interleaving_with_essential' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nonempty_persistencePartialMatching_of_interleaving_with_essential

#check MetricReconstruction.persistenceBottleneckDistance_le_interleavingDist_with_essential

/--
info: 'MetricReconstruction.persistenceBottleneckDistance_le_interleavingDist_with_essential' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceBottleneckDistance_le_interleavingDist_with_essential

#check MetricReconstruction.vietorisRipsLt_thickening_existsRightClosedBarcode

/--
info: 'MetricReconstruction.vietorisRipsLt_thickening_existsRightClosedBarcode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLt_thickening_existsRightClosedBarcode

#check MetricReconstruction.vietorisRipsLt_thickening_existsRightClosedBarcode_degreeZero

/--
info: 'MetricReconstruction.vietorisRipsLt_thickening_existsRightClosedBarcode_degreeZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLt_thickening_existsRightClosedBarcode_degreeZero

#check MetricReconstruction.vietorisRipsLt_thickening_bottleneckDistance_le_with_essential

/--
info: 'MetricReconstruction.vietorisRipsLt_thickening_bottleneckDistance_le_with_essential' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLt_thickening_bottleneckDistance_le_with_essential

#check MetricReconstruction.corollary_6_13_finite_open

/--
info: 'MetricReconstruction.corollary_6_13_finite_open' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.corollary_6_13_finite_open

#check TopComb.exists_cochain_decomposition_of_inf

/--
info: 'TopComb.exists_cochain_decomposition_of_inf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cochain_decomposition_of_inf

#check TopComb.exists_cocycle_decomposition_of_inf

/--
info: 'TopComb.exists_cocycle_decomposition_of_inf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cocycle_decomposition_of_inf

#check TopComb.mayerVietorisδ_homologyπ_of_chains

/--
info: 'TopComb.mayerVietorisδ_homologyπ_of_chains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mayerVietorisδ_homologyπ_of_chains

#check TopComb.singular_mayerVietorisδ_homologyπ_of_chains

/--
info: 'TopComb.singular_mayerVietorisδ_homologyπ_of_chains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singular_mayerVietorisδ_homologyπ_of_chains

#check TopComb.mayerVietorisCochainδ_homologyπ_of_cochains

/--
info: 'TopComb.mayerVietorisCochainδ_homologyπ_of_cochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mayerVietorisCochainδ_homologyπ_of_cochains

#check TopComb.exists_relativeHomology_decomposition_of_finite_open_cover

/--
info: 'TopComb.exists_relativeHomology_decomposition_of_finite_open_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_relativeHomology_decomposition_of_finite_open_cover

#check MetricReconstruction.exists_karcherMinimizer_of_complete_catZero

/--
info: 'MetricReconstruction.exists_karcherMinimizer_of_complete_catZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_karcherMinimizer_of_complete_catZero

#check MetricReconstruction.isFrechetBarycenter_two_iff_eq_catZeroKarcherMean

/--
info: 'MetricReconstruction.isFrechetBarycenter_two_iff_eq_catZeroKarcherMean' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isFrechetBarycenter_two_iff_eq_catZeroKarcherMean

#check MetricReconstruction.lipschitzWith_catZeroKarcherMean

/--
info: 'MetricReconstruction.lipschitzWith_catZeroKarcherMean' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.lipschitzWith_catZeroKarcherMean

#check MetricReconstruction.vietorisRipsLt_karcher_of_complete_catZero

/--
info: 'MetricReconstruction.vietorisRipsLt_karcher_of_complete_catZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLt_karcher_of_complete_catZero

#check MetricReconstruction.vietorisRipsLe_karcher_of_complete_catZero

/--
info: 'MetricReconstruction.vietorisRipsLe_karcher_of_complete_catZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietorisRipsLe_karcher_of_complete_catZero

#check MetricReconstruction.cechLt_karcher_of_complete_catZero

/--
info: 'MetricReconstruction.cechLt_karcher_of_complete_catZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cechLt_karcher_of_complete_catZero

#check MetricReconstruction.cechLe_karcher_of_complete_catZero

/--
info: 'MetricReconstruction.cechLe_karcher_of_complete_catZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cechLe_karcher_of_complete_catZero

#check MetricReconstruction.toThickening_openRips_homotopyEquiv_of_complete_catZero

/--
info: 'MetricReconstruction.toThickening_openRips_homotopyEquiv_of_complete_catZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_openRips_homotopyEquiv_of_complete_catZero

#check MetricReconstruction.toThickening_openCech_homotopyEquiv_of_complete_catZero

/--
info: 'MetricReconstruction.toThickening_openCech_homotopyEquiv_of_complete_catZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_openCech_homotopyEquiv_of_complete_catZero

#check MetricReconstruction.cwType_thickening_of_countable_open_face_cover

/--
info: 'MetricReconstruction.cwType_thickening_of_countable_open_face_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cwType_thickening_of_countable_open_face_cover

#check MetricReconstruction.toThickening_homotopyEquiv_of_separable_open_face_cover

/--
info: 'MetricReconstruction.toThickening_homotopyEquiv_of_separable_open_face_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_homotopyEquiv_of_separable_open_face_cover

#check MetricReconstruction.toThickening_openRips_homotopyEquiv_of_separable

/--
info: 'MetricReconstruction.toThickening_openRips_homotopyEquiv_of_separable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_openRips_homotopyEquiv_of_separable

#check MetricReconstruction.toThickening_openCech_homotopyEquiv_of_separable

/--
info: 'MetricReconstruction.toThickening_openCech_homotopyEquiv_of_separable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_openCech_homotopyEquiv_of_separable

#check MetricReconstruction.exists_persistenceRank_eq_decoratedCounts

/--
info: 'MetricReconstruction.exists_persistenceRank_eq_decoratedCounts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_persistenceRank_eq_decoratedCounts

#check MetricReconstruction.persistenceRank_decoratedBarModule

/--
info: 'MetricReconstruction.persistenceRank_decoratedBarModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceRank_decoratedBarModule

#check MetricReconstruction.isQTame_decoratedBarModule_iff

/--
info: 'MetricReconstruction.isQTame_decoratedBarModule_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isQTame_decoratedBarModule_iff

#check MetricReconstruction.persistencePointMultiplicity_eq_add_decorations

/--
info: 'MetricReconstruction.persistencePointMultiplicity_eq_add_decorations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistencePointMultiplicity_eq_add_decorations

#check MetricReconstruction.PersistenceDiagramRectangle.count_eq_sum_decoratedContribution

/--
info: 'MetricReconstruction.PersistenceDiagramRectangle.count_eq_sum_decoratedContribution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PersistenceDiagramRectangle.count_eq_sum_decoratedContribution

#check MetricReconstruction.persistenceFinitePointMultiplicity_eq_add_decorations

/--
info: 'MetricReconstruction.persistenceFinitePointMultiplicity_eq_add_decorations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceFinitePointMultiplicity_eq_add_decorations

#check MetricReconstruction.PersistenceDiagramRectangle.count_eq_sum_finiteDecoratedContribution

/--
info: 'MetricReconstruction.PersistenceDiagramRectangle.count_eq_sum_finiteDecoratedContribution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PersistenceDiagramRectangle.count_eq_sum_finiteDecoratedContribution

#check MetricReconstruction.PersistenceDiagramRectangle.countFromZero_eq_sum_finiteDecoratedContribution

/--
info: 'MetricReconstruction.PersistenceDiagramRectangle.countFromZero_eq_sum_finiteDecoratedContribution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PersistenceDiagramRectangle.countFromZero_eq_sum_finiteDecoratedContribution

#check MetricReconstruction.card_persistenceEssentialLabels_alive

/--
info: 'MetricReconstruction.card_persistenceEssentialLabels_alive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.card_persistenceEssentialLabels_alive

#check MetricReconstruction.card_persistenceEssentialLabels_eq_birthSide

/--
info: 'MetricReconstruction.card_persistenceEssentialLabels_eq_birthSide' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.card_persistenceEssentialLabels_eq_birthSide

#check MetricReconstruction.persistenceRank_decoratedEssentialBarModule

/--
info: 'MetricReconstruction.persistenceRank_decoratedEssentialBarModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceRank_decoratedEssentialBarModule

#check MetricReconstruction.persistenceEssentialDecoratedMultiplicity_decoratedBarModule

/--
info: 'MetricReconstruction.persistenceEssentialDecoratedMultiplicity_decoratedBarModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceEssentialDecoratedMultiplicity_decoratedBarModule

#check MetricReconstruction.exists_persistenceEssentialLabel_equiv_of_iso_decoratedBarModule

/--
info: 'MetricReconstruction.exists_persistenceEssentialLabel_equiv_of_iso_decoratedBarModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_persistenceEssentialLabel_equiv_of_iso_decoratedBarModule

#check MetricReconstruction.persistenceFiniteDecoratedPointMultiplicity_decoratedBarModule

/--
info: 'MetricReconstruction.persistenceFiniteDecoratedPointMultiplicity_decoratedBarModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceFiniteDecoratedPointMultiplicity_decoratedBarModule

#check MetricReconstruction.exists_persistenceDiagramLabel_equiv_of_decoratedBarModule

/--
info: 'MetricReconstruction.exists_persistenceDiagramLabel_equiv_of_decoratedBarModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_persistenceDiagramLabel_equiv_of_decoratedBarModule

#check MetricReconstruction.persistenceDiagramBottleneckDistance_decoratedBarModule_eq

/--
info: 'MetricReconstruction.persistenceDiagramBottleneckDistance_decoratedBarModule_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceDiagramBottleneckDistance_decoratedBarModule_eq

#check TopComb.catZero_quadrilateral_inequality

/--
info: 'TopComb.catZero_quadrilateral_inequality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.catZero_quadrilateral_inequality

#check TopComb.catZero_dist_geodesicSegments_le

/--
info: 'TopComb.catZero_dist_geodesicSegments_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.catZero_dist_geodesicSegments_le

#check TopComb.contractibleSpace_of_catZero

/--
info: 'TopComb.contractibleSpace_of_catZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_of_catZero

#check TopComb.simplicialRelativeCap_homologyπ

/--
info: 'TopComb.simplicialRelativeCap_homologyπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialRelativeCap_homologyπ

#check TopComb.simplicialRelativeCap_toSSetPair

/--
info: 'TopComb.simplicialRelativeCap_toSSetPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialRelativeCap_toSSetPair

#check TopComb.simplicialRelativeCap_smallSingularSubcomplexPairToUnion_iso

/--
info: 'TopComb.simplicialRelativeCap_smallSingularSubcomplexPairToUnion_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialRelativeCap_smallSingularSubcomplexPairToUnion_iso

#check TopComb.simplicialCapChain_boundary_split_in_subobject

/--
info: 'TopComb.simplicialCapChain_boundary_split_in_subobject' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialCapChain_boundary_split_in_subobject

#check MetricReconstruction.cwType_thickening_of_open_separable_partition

/--
info: 'MetricReconstruction.cwType_thickening_of_open_separable_partition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cwType_thickening_of_open_separable_partition

#check MetricReconstruction.toThickening_homotopyEquiv_of_open_separable_partition

/--
info: 'MetricReconstruction.toThickening_homotopyEquiv_of_open_separable_partition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_homotopyEquiv_of_open_separable_partition

#check MetricReconstruction.toThickening_openRips_homotopyEquiv_of_open_separable_partition

/--
info: 'MetricReconstruction.toThickening_openRips_homotopyEquiv_of_open_separable_partition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_openRips_homotopyEquiv_of_open_separable_partition

#check MetricReconstruction.toThickening_openCech_homotopyEquiv_of_open_separable_partition

/--
info: 'MetricReconstruction.toThickening_openCech_homotopyEquiv_of_open_separable_partition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_openCech_homotopyEquiv_of_open_separable_partition

#check MetricReconstruction.exists_persistenceFiniteDecoratedLabel_equiv_of_decoratedBarModule

/--
info: 'MetricReconstruction.exists_persistenceFiniteDecoratedLabel_equiv_of_decoratedBarModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_persistenceFiniteDecoratedLabel_equiv_of_decoratedBarModule

#check MetricReconstruction.spinSimplexQuaternionProjection_injective

/--
info: 'MetricReconstruction.spinSimplexQuaternionProjection_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.spinSimplexQuaternionProjection_injective

#check MetricReconstruction.rotationQuotientThreeHomologyIsoQuaternionQuotient

/--
info: 'MetricReconstruction.rotationQuotientThreeHomologyIsoQuaternionQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientThreeHomologyIsoQuaternionQuotient

#check MetricReconstruction.quaternionSimplexThirdHomologyLinearEquiv

/--
info: 'MetricReconstruction.quaternionSimplexThirdHomologyLinearEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.quaternionSimplexThirdHomologyLinearEquiv

#check MetricReconstruction.isZero_quaternionSimplexHomology_of_ne

/--
info: 'MetricReconstruction.isZero_quaternionSimplexHomology_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_quaternionSimplexHomology_of_ne

#check MetricReconstruction.isZero_rotationQuotientThreeHomology_two

/--
info: 'MetricReconstruction.isZero_rotationQuotientThreeHomology_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientThreeHomology_two

#check MetricReconstruction.isZero_criticalGeodesicThreeSphereHomology_six

/--
info: 'MetricReconstruction.isZero_criticalGeodesicThreeSphereHomology_six' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalGeodesicThreeSphereHomology_six

#check MetricReconstruction.isZero_criticalChordalThreeSphereHomology_six

/--
info: 'MetricReconstruction.isZero_criticalChordalThreeSphereHomology_six' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalChordalThreeSphereHomology_six

#check MetricReconstruction.exists_persistenceFiniteDecoratedLabel_equiv_of_iso_decoratedBarModule

/--
info: 'MetricReconstruction.exists_persistenceFiniteDecoratedLabel_equiv_of_iso_decoratedBarModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_persistenceFiniteDecoratedLabel_equiv_of_iso_decoratedBarModule

#check MetricReconstruction.persistenceFiniteDecoratedBar_bornBy_iff

/--
info: 'MetricReconstruction.persistenceFiniteDecoratedBar_bornBy_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceFiniteDecoratedBar_bornBy_iff

#check MetricReconstruction.persistenceFiniteDecoratedBar_diesAfter_iff

/--
info: 'MetricReconstruction.persistenceFiniteDecoratedBar_diesAfter_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceFiniteDecoratedBar_diesAfter_iff

#check TopComb.isIso_smallSingularPairToComplement_homologyMap

/--
info: 'TopComb.isIso_smallSingularPairToComplement_homologyMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_smallSingularPairToComplement_homologyMap

#check TopComb.dualityMap_eq_simplicialRelativeCap_of_fundamental_representative

/--
info: 'TopComb.dualityMap_eq_simplicialRelativeCap_of_fundamental_representative' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dualityMap_eq_simplicialRelativeCap_of_fundamental_representative

#check MetricReconstruction.contractibleSpace_vietorisRipsLeRealization_of_catZero

/--
info: 'MetricReconstruction.contractibleSpace_vietorisRipsLeRealization_of_catZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.contractibleSpace_vietorisRipsLeRealization_of_catZero

#check MetricReconstruction.contractibleSpace_cechLeRealization_of_catZero

/--
info: 'MetricReconstruction.contractibleSpace_cechLeRealization_of_catZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.contractibleSpace_cechLeRealization_of_catZero

#check MetricReconstruction.toThickening_closedRips_homotopyEquiv_of_complete_catZero

/--
info: 'MetricReconstruction.toThickening_closedRips_homotopyEquiv_of_complete_catZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_closedRips_homotopyEquiv_of_complete_catZero

#check MetricReconstruction.toThickening_closedCech_homotopyEquiv_of_complete_catZero

/--
info: 'MetricReconstruction.toThickening_closedCech_homotopyEquiv_of_complete_catZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_closedCech_homotopyEquiv_of_complete_catZero

#check MetricReconstruction.exists_goodCover_thickening_of_budgeted_subfamilies

/--
info: 'MetricReconstruction.exists_goodCover_thickening_of_budgeted_subfamilies' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_goodCover_thickening_of_budgeted_subfamilies

#check MetricReconstruction.cwType_thickening_of_fine_starFinite_open_covers

/--
info: 'MetricReconstruction.cwType_thickening_of_fine_starFinite_open_covers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cwType_thickening_of_fine_starFinite_open_covers

#check MetricReconstruction.toThickening_homotopyEquiv_of_fine_starFinite_open_covers

/--
info: 'MetricReconstruction.toThickening_homotopyEquiv_of_fine_starFinite_open_covers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_homotopyEquiv_of_fine_starFinite_open_covers

#check MetricReconstruction.toThickening_openRips_homotopyEquiv_of_fine_starFinite_open_covers

/--
info: 'MetricReconstruction.toThickening_openRips_homotopyEquiv_of_fine_starFinite_open_covers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_openRips_homotopyEquiv_of_fine_starFinite_open_covers

#check MetricReconstruction.toThickening_openCech_homotopyEquiv_of_fine_starFinite_open_covers

/--
info: 'MetricReconstruction.toThickening_openCech_homotopyEquiv_of_fine_starFinite_open_covers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_openCech_homotopyEquiv_of_fine_starFinite_open_covers

#check MetricReconstruction.cwType_thickening_of_fine_open_partitions

/--
info: 'MetricReconstruction.cwType_thickening_of_fine_open_partitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cwType_thickening_of_fine_open_partitions

#check MetricReconstruction.toThickening_homotopyEquiv_of_fine_open_partitions

/--
info: 'MetricReconstruction.toThickening_homotopyEquiv_of_fine_open_partitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_homotopyEquiv_of_fine_open_partitions

#check MetricReconstruction.toThickening_openRips_homotopyEquiv_of_fine_open_partitions

/--
info: 'MetricReconstruction.toThickening_openRips_homotopyEquiv_of_fine_open_partitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_openRips_homotopyEquiv_of_fine_open_partitions

#check MetricReconstruction.toThickening_openCech_homotopyEquiv_of_fine_open_partitions

/--
info: 'MetricReconstruction.toThickening_openCech_homotopyEquiv_of_fine_open_partitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_openCech_homotopyEquiv_of_fine_open_partitions

#check TopComb.simplicialComplementMayerVietorisδ_homologyπ_of_split

/--
info: 'TopComb.simplicialComplementMayerVietorisδ_homologyπ_of_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialComplementMayerVietorisδ_homologyπ_of_split

#check TopComb.chainComplexMap_ι_chainProjectionToSubcomplex

/--
info: 'TopComb.chainComplexMap_ι_chainProjectionToSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainComplexMap_ι_chainProjectionToSubcomplex

#check TopComb.chainComplexMap_chainProjectionToSubcomplex

/--
info: 'TopComb.chainComplexMap_chainProjectionToSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainComplexMap_chainProjectionToSubcomplex

#check TopComb.isSplitMono_chainComplexMap_restrictι_f

/--
info: 'TopComb.isSplitMono_chainComplexMap_restrictι_f' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSplitMono_chainComplexMap_restrictι_f

#check MetricReconstruction.quaternionSphereVectorBundleOrientation

/--
info: 'MetricReconstruction.quaternionSphereVectorBundleOrientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.quaternionSphereVectorBundleOrientation

#check MetricReconstruction.quaternionThomFstHomotopyEquiv

/--
info: 'MetricReconstruction.quaternionThomFstHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.quaternionThomFstHomotopyEquiv

#check MetricReconstruction.quaternionThomSndHomotopyEquiv

/--
info: 'MetricReconstruction.quaternionThomSndHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.quaternionThomSndHomotopyEquiv

#check MetricReconstruction.quaternionThomRankHomologyIso

/--
info: 'MetricReconstruction.quaternionThomRankHomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.quaternionThomRankHomologyIso

#check MetricReconstruction.isZero_quaternionThomHomology_three

/--
info: 'MetricReconstruction.isZero_quaternionThomHomology_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_quaternionThomHomology_three

#check MetricReconstruction.rotationQuotientThreeZerothHomologyLinearEquiv

/--
info: 'MetricReconstruction.rotationQuotientThreeZerothHomologyLinearEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientThreeZerothHomologyLinearEquiv

#check MetricReconstruction.rotationQuotientThreeThirdHomologyLinearEquiv

/--
info: 'MetricReconstruction.rotationQuotientThreeThirdHomologyLinearEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientThreeThirdHomologyLinearEquiv

#check MetricReconstruction.criticalGeodesicThreeSphereSeventhHomologyLinearEquiv

/--
info: 'MetricReconstruction.criticalGeodesicThreeSphereSeventhHomologyLinearEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalGeodesicThreeSphereSeventhHomologyLinearEquiv

#check MetricReconstruction.criticalChordalThreeSphereSeventhHomologyLinearEquiv

/--
info: 'MetricReconstruction.criticalChordalThreeSphereSeventhHomologyLinearEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalChordalThreeSphereSeventhHomologyLinearEquiv

#check MetricReconstruction.isZero_rotationQuotientThreePrimeFieldHomology

/--
info: 'MetricReconstruction.isZero_rotationQuotientThreePrimeFieldHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientThreePrimeFieldHomology

#check MetricReconstruction.isZero_rotationQuotientThreeHomology_four

/--
info: 'MetricReconstruction.isZero_rotationQuotientThreeHomology_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientThreeHomology_four

#check MetricReconstruction.isZero_rotationQuotientThreeHomology_of_ne

/--
info: 'MetricReconstruction.isZero_rotationQuotientThreeHomology_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientThreeHomology_of_ne

#check MetricReconstruction.isZero_criticalGeodesicThreeSphereHomology_eight

/--
info: 'MetricReconstruction.isZero_criticalGeodesicThreeSphereHomology_eight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalGeodesicThreeSphereHomology_eight

#check MetricReconstruction.isZero_criticalChordalThreeSphereHomology_eight

/--
info: 'MetricReconstruction.isZero_criticalChordalThreeSphereHomology_eight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalChordalThreeSphereHomology_eight

#check MetricReconstruction.exists_fine_starFinite_open_covers_of_open_separable_pieces

/--
info: 'MetricReconstruction.exists_fine_starFinite_open_covers_of_open_separable_pieces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_fine_starFinite_open_covers_of_open_separable_pieces

#check MetricReconstruction.toThickening_openRips_homotopyEquiv_of_open_separable_pieces

/--
info: 'MetricReconstruction.toThickening_openRips_homotopyEquiv_of_open_separable_pieces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_openRips_homotopyEquiv_of_open_separable_pieces

#check MetricReconstruction.toThickening_openCech_homotopyEquiv_of_open_separable_pieces

/--
info: 'MetricReconstruction.toThickening_openCech_homotopyEquiv_of_open_separable_pieces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_openCech_homotopyEquiv_of_open_separable_pieces

#check MetricReconstruction.isZero_criticalGeodesicThreeSphereHomology_of_ne

/--
info: 'MetricReconstruction.isZero_criticalGeodesicThreeSphereHomology_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalGeodesicThreeSphereHomology_of_ne

#check MetricReconstruction.isZero_criticalChordalThreeSphereHomology_of_ne

/--
info: 'MetricReconstruction.isZero_criticalChordalThreeSphereHomology_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalChordalThreeSphereHomology_of_ne

#check MetricReconstruction.exists_disjoint_open_basis_families

/--
info: 'MetricReconstruction.exists_disjoint_open_basis_families' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_disjoint_open_basis_families

#check MetricReconstruction.exists_goodCover_thickening_of_open_face_enlargements

/--
info: 'MetricReconstruction.exists_goodCover_thickening_of_open_face_enlargements' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_goodCover_thickening_of_open_face_enlargements

#check MetricReconstruction.cwType_thickening_of_open_face_enlargements

/--
info: 'MetricReconstruction.cwType_thickening_of_open_face_enlargements' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cwType_thickening_of_open_face_enlargements

#check MetricReconstruction.toThickening_homotopyEquiv_of_open_face_enlargements

/--
info: 'MetricReconstruction.toThickening_homotopyEquiv_of_open_face_enlargements' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_homotopyEquiv_of_open_face_enlargements

#check MetricReconstruction.toThickening_openRips_homotopyEquiv

/--
info: 'MetricReconstruction.toThickening_openRips_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_openRips_homotopyEquiv

#check MetricReconstruction.toThickening_openCech_homotopyEquiv

/--
info: 'MetricReconstruction.toThickening_openCech_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_openCech_homotopyEquiv

#check MetricReconstruction.isTwoConnected_rotationSpin

/--
info: 'MetricReconstruction.isTwoConnected_rotationSpin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isTwoConnected_rotationSpin

#check MetricReconstruction.rotationQuotientLowHomologyIsoBinaryGroup

/--
info: 'MetricReconstruction.rotationQuotientLowHomologyIsoBinaryGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientLowHomologyIsoBinaryGroup

#check MetricReconstruction.finite_rotationQuotientSecondHomology

/--
info: 'MetricReconstruction.finite_rotationQuotientSecondHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finite_rotationQuotientSecondHomology

#check MetricReconstruction.index_nsmul_id_rotationQuotientSecondHomology_eq_zero

/--
info: 'MetricReconstruction.index_nsmul_id_rotationQuotientSecondHomology_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.index_nsmul_id_rotationQuotientSecondHomology_eq_zero

#check MetricReconstruction.div_prime_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero

/--
info: 'MetricReconstruction.div_prime_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.div_prime_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero

#check MetricReconstruction.nsmul24_id_rotationQuotientFourSecondHomology_eq_zero

/--
info: 'MetricReconstruction.nsmul24_id_rotationQuotientFourSecondHomology_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nsmul24_id_rotationQuotientFourSecondHomology_eq_zero

#check MetricReconstruction.nsmul24_id_rotationQuotientFiveSecondHomology_eq_zero

/--
info: 'MetricReconstruction.nsmul24_id_rotationQuotientFiveSecondHomology_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nsmul24_id_rotationQuotientFiveSecondHomology_eq_zero

#check MetricReconstruction.exists_uniform_circumradius_factor_of_le_hemisphereDiameter

/--
info: 'MetricReconstruction.exists_uniform_circumradius_factor_of_le_hemisphereDiameter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_uniform_circumradius_factor_of_le_hemisphereDiameter

#check MetricReconstruction.metricApprox_openClosedRips_thickening_reconstruction_of_lt_hemisphereRadius

/--
info: 'MetricReconstruction.metricApprox_openClosedRips_thickening_reconstruction_of_lt_hemisphereRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.metricApprox_openClosedRips_thickening_reconstruction_of_lt_hemisphereRadius

#check MetricReconstruction.corollary_6_8_of_correspondenceEGHDist_of_lt_hemisphereRadius

/--
info: 'MetricReconstruction.corollary_6_8_of_correspondenceEGHDist_of_lt_hemisphereRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.corollary_6_8_of_correspondenceEGHDist_of_lt_hemisphereRadius

#check MetricReconstruction.corollary_6_8_of_ghDist_of_lt_hemisphereRadius

/--
info: 'MetricReconstruction.corollary_6_8_of_ghDist_of_lt_hemisphereRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.corollary_6_8_of_ghDist_of_lt_hemisphereRadius

#check MetricReconstruction.corollary_6_8_openRealization_of_correspondenceEGHDist_of_lt_hemisphereRadius

/--
info: 'MetricReconstruction.corollary_6_8_openRealization_of_correspondenceEGHDist_of_lt_hemisphereRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.corollary_6_8_openRealization_of_correspondenceEGHDist_of_lt_hemisphereRadius

#check MetricReconstruction.corollary_6_8_openRealization_of_ghDist_of_lt_hemisphereRadius

/--
info: 'MetricReconstruction.corollary_6_8_openRealization_of_ghDist_of_lt_hemisphereRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.corollary_6_8_openRealization_of_ghDist_of_lt_hemisphereRadius

#check TopComb.mayerVietorisCochainδ_homologyπ_of_same_ambient_split

/--
info: 'TopComb.mayerVietorisCochainδ_homologyπ_of_same_ambient_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mayerVietorisCochainδ_homologyπ_of_same_ambient_split

#check TopComb.isIso_homologyMap_cochainComplexMap_singularComplementPairComparison

/--
info: 'TopComb.isIso_homologyMap_cochainComplexMap_singularComplementPairComparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_homologyMap_cochainComplexMap_singularComplementPairComparison

#check TopComb.singularSmallComplementMayerVietorisδ_comp_pairComparison

/--
info: 'TopComb.singularSmallComplementMayerVietorisδ_comp_pairComparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularSmallComplementMayerVietorisδ_comp_pairComparison

#check TopComb.singularSmallComplementMayerVietorisδ_eq_compl

/--
info: 'TopComb.singularSmallComplementMayerVietorisδ_eq_compl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularSmallComplementMayerVietorisδ_eq_compl

#check TopComb.singularCohomologyComplMayerVietorisδ_homologyπ_of_split

/--
info: 'TopComb.singularCohomologyComplMayerVietorisδ_homologyπ_of_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCohomologyComplMayerVietorisδ_homologyπ_of_split

#check MetricReconstruction.nonempty_spinHomology_succIso

/--
info: 'MetricReconstruction.nonempty_spinHomology_succIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nonempty_spinHomology_succIso

#check MetricReconstruction.finrank_fieldHomology_eight_pos_of_unital_mul

/--
info: 'MetricReconstruction.finrank_fieldHomology_eight_pos_of_unital_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_fieldHomology_eight_pos_of_unital_mul

#check MetricReconstruction.isZero_spinSixRationalHomology_of_notMem

/--
info: 'MetricReconstruction.isZero_spinSixRationalHomology_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_spinSixRationalHomology_of_notMem

#check MetricReconstruction.isZero_rotationQuotientFiveRationalHomology_of_notMem

/--
info: 'MetricReconstruction.isZero_rotationQuotientFiveRationalHomology_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientFiveRationalHomology_of_notMem

#check MetricReconstruction.finrank_rotationQuotientFiveRationalHomology

/--
info: 'MetricReconstruction.finrank_rotationQuotientFiveRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientFiveRationalHomology

#check MetricReconstruction.isZero_rotationQuotientFourthRationalHomology

/--
info: 'MetricReconstruction.isZero_rotationQuotientFourthRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientFourthRationalHomology

#check MetricReconstruction.finrank_criticalGeodesicFiveSphereRationalHomology

/--
info: 'MetricReconstruction.finrank_criticalGeodesicFiveSphereRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalGeodesicFiveSphereRationalHomology

#check MetricReconstruction.finrank_criticalChordalFiveSphereRationalHomology

/--
info: 'MetricReconstruction.finrank_criticalChordalFiveSphereRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalChordalFiveSphereRationalHomology

#check MetricReconstruction.isZero_topPred_coinvariantHomology

/--
info: 'MetricReconstruction.isZero_topPred_coinvariantHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_topPred_coinvariantHomology

#check MetricReconstruction.isZero_rotationQuotientCodimensionOnePrimeFieldHomology

/--
info: 'MetricReconstruction.isZero_rotationQuotientCodimensionOnePrimeFieldHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientCodimensionOnePrimeFieldHomology

#check MetricReconstruction.isZero_rotationQuotientCodimensionTwoHomology

/--
info: 'MetricReconstruction.isZero_rotationQuotientCodimensionTwoHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientCodimensionTwoHomology

#check MetricReconstruction.isZero_criticalGeodesicSphereCodimensionTwoHomology

/--
info: 'MetricReconstruction.isZero_criticalGeodesicSphereCodimensionTwoHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalGeodesicSphereCodimensionTwoHomology

#check MetricReconstruction.isZero_criticalChordalSphereCodimensionTwoHomology

/--
info: 'MetricReconstruction.isZero_criticalChordalSphereCodimensionTwoHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalChordalSphereCodimensionTwoHomology

#check MetricReconstruction.mem_ball_of_isCircumcenter_of_le_hemisphereRadius

/--
info: 'MetricReconstruction.mem_ball_of_isCircumcenter_of_le_hemisphereRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.mem_ball_of_isCircumcenter_of_le_hemisphereRadius

#check MetricReconstruction.exists_nested_rips_face_centers_of_circumradius_bound

/--
info: 'MetricReconstruction.exists_nested_rips_face_centers_of_circumradius_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_nested_rips_face_centers_of_circumradius_bound

#check MetricReconstruction.closedRips_realization_reconstruction_of_lt_hemisphereRadius

/--
info: 'MetricReconstruction.closedRips_realization_reconstruction_of_lt_hemisphereRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.closedRips_realization_reconstruction_of_lt_hemisphereRadius

#check MetricReconstruction.corollary_6_8_closedRealization_of_correspondenceEGHDist_of_lt_hemisphereRadius

/--
info: 'MetricReconstruction.corollary_6_8_closedRealization_of_correspondenceEGHDist_of_lt_hemisphereRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.corollary_6_8_closedRealization_of_correspondenceEGHDist_of_lt_hemisphereRadius

#check MetricReconstruction.corollary_6_8_closedRealization_of_ghDist_of_lt_hemisphereRadius

/--
info: 'MetricReconstruction.corollary_6_8_closedRealization_of_ghDist_of_lt_hemisphereRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.corollary_6_8_closedRealization_of_ghDist_of_lt_hemisphereRadius

#check MetricReconstruction.cechLt_thickening_interleavingDist_le

/--
info: 'MetricReconstruction.cechLt_thickening_interleavingDist_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cechLt_thickening_interleavingDist_le

#check MetricReconstruction.cechLe_thickening_interleavingDist_le

/--
info: 'MetricReconstruction.cechLe_thickening_interleavingDist_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cechLe_thickening_interleavingDist_le

#check MetricReconstruction.cechLtRealizationAtPos

/--
info: 'MetricReconstruction.cechLtRealizationAtPos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cechLtRealizationAtPos

#check MetricReconstruction.cechLeRealizationAtPos

/--
info: 'MetricReconstruction.cechLeRealizationAtPos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cechLeRealizationAtPos

#check MetricReconstruction.cechLt_realization_interleavingDist_le

/--
info: 'MetricReconstruction.cechLt_realization_interleavingDist_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cechLt_realization_interleavingDist_le

#check MetricReconstruction.cechLe_realization_interleavingDist_le

/--
info: 'MetricReconstruction.cechLe_realization_interleavingDist_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cechLe_realization_interleavingDist_le

#check MetricReconstruction.cechLt_realization_thickening_interleavingDist_eq_zero

/--
info: 'MetricReconstruction.cechLt_realization_thickening_interleavingDist_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cechLt_realization_thickening_interleavingDist_eq_zero

#check MetricReconstruction.cechLe_realization_thickening_interleavingDist_eq_zero

/--
info: 'MetricReconstruction.cechLe_realization_thickening_interleavingDist_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cechLe_realization_thickening_interleavingDist_eq_zero

#check MetricReconstruction.cechClosedBall_interleaving_of_edistortion_le

/--
info: 'MetricReconstruction.cechClosedBall_interleaving_of_edistortion_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cechClosedBall_interleaving_of_edistortion_le

#check MetricReconstruction.cechClosedBall_realization_interleavingDist_le

/--
info: 'MetricReconstruction.cechClosedBall_realization_interleavingDist_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cechClosedBall_realization_interleavingDist_le

#check MetricReconstruction.cechClosedBall_thickening_interleavingDist_le

/--
info: 'MetricReconstruction.cechClosedBall_thickening_interleavingDist_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cechClosedBall_thickening_interleavingDist_le

#check TopComb.isIso_singularHomologyMap_sphereFibrationProjection

/--
info: 'TopComb.isIso_singularHomologyMap_sphereFibrationProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_singularHomologyMap_sphereFibrationProjection

#check TopComb.isSplitMono_singularChainComplexMap_excisionMap_f

/--
info: 'TopComb.isSplitMono_singularChainComplexMap_excisionMap_f' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSplitMono_singularChainComplexMap_excisionMap_f

#check TopComb.simplicial_mayerVietorisδ_homologyπ_of_cap_split

/--
info: 'TopComb.simplicial_mayerVietorisδ_homologyπ_of_cap_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicial_mayerVietorisδ_homologyπ_of_cap_split

#check TopComb.exists_overlap_relative_cycle_of_split

/--
info: 'TopComb.exists_overlap_relative_cycle_of_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_overlap_relative_cycle_of_split

#check TopComb.exists_overlap_fundamental_cycle_of_split

/--
info: 'TopComb.exists_overlap_fundamental_cycle_of_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_overlap_fundamental_cycle_of_split

#check TopComb.isSplitMono_chainComplexMap_smallSingularPairPreimageMap_f

/--
info: 'TopComb.isSplitMono_chainComplexMap_smallSingularPairPreimageMap_f' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSplitMono_chainComplexMap_smallSingularPairPreimageMap_f

#check TopComb.smallSingularPairToComplement_preimage_naturality

/--
info: 'TopComb.smallSingularPairToComplement_preimage_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallSingularPairToComplement_preimage_naturality

#check MetricReconstruction.finrank_fieldHomology_add_pos_of_unital_mul

/--
info: 'MetricReconstruction.finrank_fieldHomology_add_pos_of_unital_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_fieldHomology_add_pos_of_unital_mul

#check MetricReconstruction.finrank_fieldHomology_eq_zero_of_even_unital_mul

/--
info: 'MetricReconstruction.finrank_fieldHomology_eq_zero_of_even_unital_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_fieldHomology_eq_zero_of_even_unital_mul

#check MetricReconstruction.isZero_quaternionSpaceFormSecondHomology

/--
info: 'MetricReconstruction.isZero_quaternionSpaceFormSecondHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_quaternionSpaceFormSecondHomology

#check MetricReconstruction.subsingleton_quaternionGroupFour_groupHomology_two

/--
info: 'MetricReconstruction.subsingleton_quaternionGroupFour_groupHomology_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.subsingleton_quaternionGroupFour_groupHomology_two

#check MetricReconstruction.exists_orderOf_eight_spinSimplexGroup

/--
info: 'MetricReconstruction.exists_orderOf_eight_spinSimplexGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_orderOf_eight_spinSimplexGroup

#check MetricReconstruction.exists_quaternionGroupFour_embedding_binarySimplex

/--
info: 'MetricReconstruction.exists_quaternionGroupFour_embedding_binarySimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_quaternionGroupFour_embedding_binarySimplex

#check MetricReconstruction.div_sixteen_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero

/--
info: 'MetricReconstruction.div_sixteen_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.div_sixteen_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero

#check MetricReconstruction.nsmul3_id_rotationQuotientFourSecondHomology_eq_zero

/--
info: 'MetricReconstruction.nsmul3_id_rotationQuotientFourSecondHomology_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nsmul3_id_rotationQuotientFourSecondHomology_eq_zero

#check MetricReconstruction.nsmul3_id_rotationQuotientFiveSecondHomology_eq_zero

/--
info: 'MetricReconstruction.nsmul3_id_rotationQuotientFiveSecondHomology_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nsmul3_id_rotationQuotientFiveSecondHomology_eq_zero

#check MetricReconstruction.rotationQuotientCodimensionTwoPrimeFieldHomologyIsoGroupCohomology

/--
info: 'MetricReconstruction.rotationQuotientCodimensionTwoPrimeFieldHomologyIsoGroupCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientCodimensionTwoPrimeFieldHomologyIsoGroupCohomology

#check MetricReconstruction.rotationQuotientCodimensionThreePrimeTorsionLinearEquivDual

/--
info: 'MetricReconstruction.rotationQuotientCodimensionThreePrimeTorsionLinearEquivDual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientCodimensionThreePrimeTorsionLinearEquivDual

#check MetricReconstruction.injective_prime_nsmul_rotationQuotientCodimensionThree_iff

/--
info: 'MetricReconstruction.injective_prime_nsmul_rotationQuotientCodimensionThree_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.injective_prime_nsmul_rotationQuotientCodimensionThree_iff

#check MetricReconstruction.factorial_nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree

/--
info: 'MetricReconstruction.factorial_nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.factorial_nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree

#check MetricReconstruction.injective_prime_nsmul_rotationQuotientFourHomology_seven

/--
info: 'MetricReconstruction.injective_prime_nsmul_rotationQuotientFourHomology_seven' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.injective_prime_nsmul_rotationQuotientFourHomology_seven

#check MetricReconstruction.injective_prime_nsmul_rotationQuotientFiveHomology_twelve

/--
info: 'MetricReconstruction.injective_prime_nsmul_rotationQuotientFiveHomology_twelve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.injective_prime_nsmul_rotationQuotientFiveHomology_twelve

#check MetricReconstruction.nsmul9_eq_zero_of_isOfFinAddOrder_rotationQuotientFourHomology_seven

/--
info: 'MetricReconstruction.nsmul9_eq_zero_of_isOfFinAddOrder_rotationQuotientFourHomology_seven' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nsmul9_eq_zero_of_isOfFinAddOrder_rotationQuotientFourHomology_seven

#check MetricReconstruction.nsmul9_eq_zero_of_isOfFinAddOrder_rotationQuotientFiveHomology_twelve

/--
info: 'MetricReconstruction.nsmul9_eq_zero_of_isOfFinAddOrder_rotationQuotientFiveHomology_twelve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nsmul9_eq_zero_of_isOfFinAddOrder_rotationQuotientFiveHomology_twelve

#check MetricReconstruction.isZero_rotationQuotientFifthRationalHomology

/--
info: 'MetricReconstruction.isZero_rotationQuotientFifthRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientFifthRationalHomology

#check MetricReconstruction.isZero_rotationQuotientSixthRationalHomology

/--
info: 'MetricReconstruction.isZero_rotationQuotientSixthRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientSixthRationalHomology

#check MetricReconstruction.finrank_rotationQuotientSixRationalHomology

/--
info: 'MetricReconstruction.finrank_rotationQuotientSixRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientSixRationalHomology

#check MetricReconstruction.finrank_criticalGeodesicSixSphereRationalHomology

/--
info: 'MetricReconstruction.finrank_criticalGeodesicSixSphereRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalGeodesicSixSphereRationalHomology

#check MetricReconstruction.finrank_criticalChordalSixSphereRationalHomology

/--
info: 'MetricReconstruction.finrank_criticalChordalSixSphereRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalChordalSixSphereRationalHomology

#check TopComb.simplicialRelativeCap_homologyπ_of_chain_lift

/--
info: 'TopComb.simplicialRelativeCap_homologyπ_of_chain_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialRelativeCap_homologyπ_of_chain_lift

#check MetricReconstruction.finrank_spinEightRationalHomology

/--
info: 'MetricReconstruction.finrank_spinEightRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_spinEightRationalHomology

#check MetricReconstruction.finrank_rotationQuotientSevenRationalHomology

/--
info: 'MetricReconstruction.finrank_rotationQuotientSevenRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientSevenRationalHomology

#check MetricReconstruction.finrank_criticalGeodesicSevenSphereRationalHomology

/--
info: 'MetricReconstruction.finrank_criticalGeodesicSevenSphereRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalGeodesicSevenSphereRationalHomology

#check MetricReconstruction.finrank_criticalChordalSevenSphereRationalHomology

/--
info: 'MetricReconstruction.finrank_criticalChordalSevenSphereRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalChordalSevenSphereRationalHomology

#check MetricReconstruction.toThickening_closedRips_homotopyEquiv_of_edistortion_lt_of_lt_hemisphereRadius

/--
info: 'MetricReconstruction.toThickening_closedRips_homotopyEquiv_of_edistortion_lt_of_lt_hemisphereRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_closedRips_homotopyEquiv_of_edistortion_lt_of_lt_hemisphereRadius

#check MetricReconstruction.toThickening_closedRips_homotopyEquiv_of_correspondenceEGHDist_of_lt_hemisphereRadius

/--
info: 'MetricReconstruction.toThickening_closedRips_homotopyEquiv_of_correspondenceEGHDist_of_lt_hemisphereRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_closedRips_homotopyEquiv_of_correspondenceEGHDist_of_lt_hemisphereRadius

#check MetricReconstruction.toThickening_closedRips_homotopyEquiv_of_ghDist_of_lt_hemisphereRadius

/--
info: 'MetricReconstruction.toThickening_closedRips_homotopyEquiv_of_ghDist_of_lt_hemisphereRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_closedRips_homotopyEquiv_of_ghDist_of_lt_hemisphereRadius

#check MetricReconstruction.toThickening_closedRips_homotopyEquiv_of_lt_hemisphereRadius

/--
info: 'MetricReconstruction.toThickening_closedRips_homotopyEquiv_of_lt_hemisphereRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.toThickening_closedRips_homotopyEquiv_of_lt_hemisphereRadius

#check MetricReconstruction.closedRipsRealizationPersistentHomologyIso_of_correspondenceEGHDist_of_lt_hemisphereRadius

/--
info: 'MetricReconstruction.closedRipsRealizationPersistentHomologyIso_of_correspondenceEGHDist_of_lt_hemisphereRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.closedRipsRealizationPersistentHomologyIso_of_correspondenceEGHDist_of_lt_hemisphereRadius

#check MetricReconstruction.closedRips_realization_reconstruction_with_local_section_of_lt_hemisphereRadius

/--
info: 'MetricReconstruction.closedRips_realization_reconstruction_with_local_section_of_lt_hemisphereRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.closedRips_realization_reconstruction_with_local_section_of_lt_hemisphereRadius

#check MetricReconstruction.metricApprox_openClosedRips_thickening_reconstruction_with_local_sections_of_lt_hemisphereRadius

/--
info: 'MetricReconstruction.metricApprox_openClosedRips_thickening_reconstruction_with_local_sections_of_lt_hemisphereRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.metricApprox_openClosedRips_thickening_reconstruction_with_local_sections_of_lt_hemisphereRadius

#check MetricReconstruction.exists_persistenceFiniteDecoratedLabel_equiv_finiteDiagram

/--
info: 'MetricReconstruction.exists_persistenceFiniteDecoratedLabel_equiv_finiteDiagram' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_persistenceFiniteDecoratedLabel_equiv_finiteDiagram

#check MetricReconstruction.exists_persistenceDecoratedDiagramLabel_equiv_diagram

/--
info: 'MetricReconstruction.exists_persistenceDecoratedDiagramLabel_equiv_diagram' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_persistenceDecoratedDiagramLabel_equiv_diagram

#check MetricReconstruction.persistenceDecoratedDiagramBottleneckDistance_eq

/--
info: 'MetricReconstruction.persistenceDecoratedDiagramBottleneckDistance_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceDecoratedDiagramBottleneckDistance_eq

#check MetricReconstruction.persistenceDecoratedDiagramBottleneckDistance_le_interleavingDist

/--
info: 'MetricReconstruction.persistenceDecoratedDiagramBottleneckDistance_le_interleavingDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceDecoratedDiagramBottleneckDistance_le_interleavingDist

#check MetricReconstruction.isQTame_cechLt_realization

/--
info: 'MetricReconstruction.isQTame_cechLt_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isQTame_cechLt_realization

#check MetricReconstruction.isQTame_cechLe_realization

/--
info: 'MetricReconstruction.isQTame_cechLe_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isQTame_cechLe_realization

#check MetricReconstruction.isQTame_cechLt_thickening

/--
info: 'MetricReconstruction.isQTame_cechLt_thickening' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isQTame_cechLt_thickening

#check MetricReconstruction.isQTame_cechLe_thickening

/--
info: 'MetricReconstruction.isQTame_cechLe_thickening' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isQTame_cechLe_thickening

#check MetricReconstruction.cechLt_realization_bottleneckDistance_le

/--
info: 'MetricReconstruction.cechLt_realization_bottleneckDistance_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cechLt_realization_bottleneckDistance_le

#check MetricReconstruction.cechLe_realization_bottleneckDistance_le

/--
info: 'MetricReconstruction.cechLe_realization_bottleneckDistance_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cechLe_realization_bottleneckDistance_le

#check MetricReconstruction.cechLt_thickening_bottleneckDistance_le

/--
info: 'MetricReconstruction.cechLt_thickening_bottleneckDistance_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cechLt_thickening_bottleneckDistance_le

#check MetricReconstruction.cechLe_thickening_bottleneckDistance_le

/--
info: 'MetricReconstruction.cechLe_thickening_bottleneckDistance_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cechLe_thickening_bottleneckDistance_le

#check MetricReconstruction.cechLt_realization_thickening_bottleneckDistance_eq_zero

/--
info: 'MetricReconstruction.cechLt_realization_thickening_bottleneckDistance_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cechLt_realization_thickening_bottleneckDistance_eq_zero

#check MetricReconstruction.cechLe_realization_thickening_bottleneckDistance_eq_zero

/--
info: 'MetricReconstruction.cechLe_realization_thickening_bottleneckDistance_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cechLe_realization_thickening_bottleneckDistance_eq_zero

#check MetricReconstruction.groupHomologyTwo_cyclicThreeProductIso

/--
info: 'MetricReconstruction.groupHomologyTwo_cyclicThreeProductIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.groupHomologyTwo_cyclicThreeProductIso

#check MetricReconstruction.rotationQuotientSecondHomology_embeds_zmodThree

/--
info: 'MetricReconstruction.rotationQuotientSecondHomology_embeds_zmodThree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientSecondHomology_embeds_zmodThree

#check MetricReconstruction.rotationQuotientSecondHomology_isZero_or_cyclicThree

/--
info: 'MetricReconstruction.rotationQuotientSecondHomology_isZero_or_cyclicThree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientSecondHomology_isZero_or_cyclicThree

#check TopComb.chainComplexπ_cochainCycle_pullback

/--
info: 'TopComb.chainComplexπ_cochainCycle_pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainComplexπ_cochainCycle_pullback

#check TopComb.homologyMap_smallSingularPairToComplement_preimage_naturality

/--
info: 'TopComb.homologyMap_smallSingularPairToComplement_preimage_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyMap_smallSingularPairToComplement_preimage_naturality

#check TopComb.exists_singular_cocycle_decomposition_of_inter

/--
info: 'TopComb.exists_singular_cocycle_decomposition_of_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_singular_cocycle_decomposition_of_inter

#check TopComb.exists_singularCohomologyComplMayerVietorisδ_small_representative

/--
info: 'TopComb.exists_singularCohomologyComplMayerVietorisδ_small_representative' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_singularCohomologyComplMayerVietorisδ_small_representative

#check MetricReconstruction.isZero_tate_zero_and_negOne_of_mono_coinvariants

/--
info: 'MetricReconstruction.isZero_tate_zero_and_negOne_of_mono_coinvariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_tate_zero_and_negOne_of_mono_coinvariants

#check MetricReconstruction.moduleProjective_of_mono_sylow_coinvariants_int

/--
info: 'MetricReconstruction.moduleProjective_of_mono_sylow_coinvariants_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.moduleProjective_of_mono_sylow_coinvariants_int

#check MetricReconstruction.moduleProjective_topOpcycles_quotientCovering

/--
info: 'MetricReconstruction.moduleProjective_topOpcycles_quotientCovering' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.moduleProjective_topOpcycles_quotientCovering

#check MetricReconstruction.finrank_singularHomology_int_eq_rat

/--
info: 'MetricReconstruction.finrank_singularHomology_int_eq_rat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_singularHomology_int_eq_rat

#check MetricReconstruction.finrank_rotationQuotientCodimensionThreeIntegralHomology

/--
info: 'MetricReconstruction.finrank_rotationQuotientCodimensionThreeIntegralHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientCodimensionThreeIntegralHomology

#check MetricReconstruction.rotationQuotientCodimensionThreeThreeTorsion_embeds_zmodThree

/--
info: 'MetricReconstruction.rotationQuotientCodimensionThreeThreeTorsion_embeds_zmodThree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientCodimensionThreeThreeTorsion_embeds_zmodThree

#check MetricReconstruction.rotationQuotientCodimensionThree_torsion_has_generator

/--
info: 'MetricReconstruction.rotationQuotientCodimensionThree_torsion_has_generator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientCodimensionThree_torsion_has_generator

#check MetricReconstruction.rotationQuotientCodimensionThreeNineTorsion_equiv_zmod

/--
info: 'MetricReconstruction.rotationQuotientCodimensionThreeNineTorsion_equiv_zmod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientCodimensionThreeNineTorsion_equiv_zmod

#check TopComb.simplicialCapChain_split_sum_of_vanishing

/--
info: 'TopComb.simplicialCapChain_split_sum_of_vanishing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialCapChain_split_sum_of_vanishing

#check TopComb.singular_mayerVietorisδ_homologyπ_of_cap_split

/--
info: 'TopComb.singular_mayerVietorisδ_homologyπ_of_cap_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singular_mayerVietorisδ_homologyπ_of_cap_split

#check TopComb.exists_relativeHomology_split_of_two_open_members

/--
info: 'TopComb.exists_relativeHomology_split_of_two_open_members' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_relativeHomology_split_of_two_open_members

#check TopComb.exists_overlap_small_relative_cycle_of_split

/--
info: 'TopComb.exists_overlap_small_relative_cycle_of_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_overlap_small_relative_cycle_of_split

#check TopComb.homologyMap_smallSingularPairToComplement_homologyπ_of_same_lift

/--
info: 'TopComb.homologyMap_smallSingularPairToComplement_homologyπ_of_same_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyMap_smallSingularPairToComplement_homologyπ_of_same_lift

#check TopComb.singular_mayerVietorisδ_relativeCap_of_split

/--
info: 'TopComb.singular_mayerVietorisδ_relativeCap_of_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singular_mayerVietorisδ_relativeCap_of_split

#check TopComb.determinantTwoCocycle_class_ne_zero

/--
info: 'TopComb.determinantTwoCocycle_class_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.determinantTwoCocycle_class_ne_zero

#check TopComb.determinantOfGroupCoordinates_eq_zero_of_mem_proper_subgroup

/--
info: 'TopComb.determinantOfGroupCoordinates_eq_zero_of_mem_proper_subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.determinantOfGroupCoordinates_eq_zero_of_mem_proper_subgroup

#check TopComb.injective_explicitMap2_of_pow_eq_one_on_kernel

/--
info: 'TopComb.injective_explicitMap2_of_pow_eq_one_on_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_explicitMap2_of_pow_eq_one_on_kernel

#check MetricReconstruction.explicitRes2_explicitCor2_eq_normalizer_index_smul

/--
info: 'MetricReconstruction.explicitRes2_explicitCor2_eq_normalizer_index_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.explicitRes2_explicitCor2_eq_normalizer_index_smul

#check MetricReconstruction.explicitCor2_ne_zero_of_normalizer_cocycle

/--
info: 'MetricReconstruction.explicitCor2_ne_zero_of_normalizer_cocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.explicitCor2_ne_zero_of_normalizer_cocycle

#check MetricReconstruction.normalizer_index_nsmul_ne_zero_of_prime_not_dvd

/--
info: 'MetricReconstruction.normalizer_index_nsmul_ne_zero_of_prime_not_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.normalizer_index_nsmul_ne_zero_of_prime_not_dvd

#check MetricReconstruction.mackeyToH_range_ne_top_of_not_mem_normalizer

/--
info: 'MetricReconstruction.mackeyToH_range_ne_top_of_not_mem_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.mackeyToH_range_ne_top_of_not_mem_normalizer

#check MetricReconstruction.threeCycle_normalizer_preserves_det

/--
info: 'MetricReconstruction.threeCycle_normalizer_preserves_det' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.threeCycle_normalizer_preserves_det

#check MetricReconstruction.threeCycleTranslationWithFixedLetters_card_range

/--
info: 'MetricReconstruction.threeCycleTranslationWithFixedLetters_card_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.threeCycleTranslationWithFixedLetters_card_range

#check MetricReconstruction.threeCycle_fixedLetters_normalizer_preserves_det

/--
info: 'MetricReconstruction.threeCycle_fixedLetters_normalizer_preserves_det' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.threeCycle_fixedLetters_normalizer_preserves_det

#check TopComb.compactSupportCohomologyι_mayerVietorisδ_eq_excision

/--
info: 'TopComb.compactSupportCohomologyι_mayerVietorisδ_eq_excision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSupportCohomologyι_mayerVietorisδ_eq_excision

#check TopComb.compactSupportCohomologyι_compact_union_mayerVietorisδ_eq_excision

/--
info: 'TopComb.compactSupportCohomologyι_compact_union_mayerVietorisδ_eq_excision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSupportCohomologyι_compact_union_mayerVietorisδ_eq_excision

#check MetricReconstruction.rotationQuotientSecondHomology_cyclicThree_of_nontrivial_alternatingGroupCohomology

/--
info: 'MetricReconstruction.rotationQuotientSecondHomology_cyclicThree_of_nontrivial_alternatingGroupCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientSecondHomology_cyclicThree_of_nontrivial_alternatingGroupCohomology

#check MetricReconstruction.nsmul_groupCohomologyThree_eq_zero_of_nsmul_groupHomologyTwo

/--
info: 'MetricReconstruction.nsmul_groupCohomologyThree_eq_zero_of_nsmul_groupHomologyTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nsmul_groupCohomologyThree_eq_zero_of_nsmul_groupHomologyTwo

#check MetricReconstruction.nsmul3_binarySimplexGroupThirdCohomology_eq_zero

/--
info: 'MetricReconstruction.nsmul3_binarySimplexGroupThirdCohomology_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nsmul3_binarySimplexGroupThirdCohomology_eq_zero

#check MetricReconstruction.nontrivial_groupCohomology_threeCycleAlternating

/--
info: 'MetricReconstruction.nontrivial_groupCohomology_threeCycleAlternating' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nontrivial_groupCohomology_threeCycleAlternating

#check MetricReconstruction.nontrivial_groupCohomology_alternating_six_or_seven

/--
info: 'MetricReconstruction.nontrivial_groupCohomology_alternating_six_or_seven' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nontrivial_groupCohomology_alternating_six_or_seven

#check MetricReconstruction.rotationQuotientSecondHomology_cyclicThree

/--
info: 'MetricReconstruction.rotationQuotientSecondHomology_cyclicThree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientSecondHomology_cyclicThree

#check TopComb.dualityMap_mayerVietorisδ_of_compact_union

/--
info: 'TopComb.dualityMap_mayerVietorisδ_of_compact_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dualityMap_mayerVietorisδ_of_compact_union

#check TopComb.dualityMap_mayerVietorisδ_apply

/--
info: 'TopComb.dualityMap_mayerVietorisδ_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dualityMap_mayerVietorisδ_apply

#check TopComb.isZero_compactSupportCohomology_of_openEmbedding_starConvex

/--
info: 'TopComb.isZero_compactSupportCohomology_of_openEmbedding_starConvex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_compactSupportCohomology_of_openEmbedding_starConvex

#check TopComb.isZero_compactSupportCohomology_of_openEmbedding_convex

/--
info: 'TopComb.isZero_compactSupportCohomology_of_openEmbedding_convex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_compactSupportCohomology_of_openEmbedding_convex

#check TopComb.bijective_dualityMap_of_convex_chart_image

/--
info: 'TopComb.bijective_dualityMap_of_convex_chart_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_dualityMap_of_convex_chart_image

#check TopComb.isZero_compactSupportCohomology_of_convex_chart_image

/--
info: 'TopComb.isZero_compactSupportCohomology_of_convex_chart_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_compactSupportCohomology_of_convex_chart_image

#check TopComb.capDuality_of_convex_extChartAt

/--
info: 'TopComb.capDuality_of_convex_extChartAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.capDuality_of_convex_extChartAt

#check TopComb.compactSupportCohomologyExtend_dualityMapOnOpen

/--
info: 'TopComb.compactSupportCohomologyExtend_dualityMapOnOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSupportCohomologyExtend_dualityMapOnOpen

#check TopComb.dualityMapOnOpen_mayerVietorisToBiprod

/--
info: 'TopComb.dualityMapOnOpen_mayerVietorisToBiprod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dualityMapOnOpen_mayerVietorisToBiprod

#check TopComb.dualityMapOnOpen_mayerVietorisFromBiprod

/--
info: 'TopComb.dualityMapOnOpen_mayerVietorisFromBiprod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dualityMapOnOpen_mayerVietorisFromBiprod

#check TopComb.isZero_compactSupportCohomology_of_open_cover

/--
info: 'TopComb.isZero_compactSupportCohomology_of_open_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_compactSupportCohomology_of_open_cover

#check TopComb.isIso_dualityMap_of_open_cover

/--
info: 'TopComb.isIso_dualityMap_of_open_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_dualityMap_of_open_cover

#check TopComb.isZero_compactSupportCohomology_iSup_of_monotone

/--
info: 'TopComb.isZero_compactSupportCohomology_iSup_of_monotone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_compactSupportCohomology_iSup_of_monotone

#check TopComb.bijective_dualityMap_iSup_of_monotone

/--
info: 'TopComb.bijective_dualityMap_iSup_of_monotone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_dualityMap_iSup_of_monotone

#check TopComb.mayerVietoris_induction_chartAt_of_monotone_iSup

/--
info: 'TopComb.mayerVietoris_induction_chartAt_of_monotone_iSup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mayerVietoris_induction_chartAt_of_monotone_iSup

#check TopComb.hasCompactSupportDuality_on_open

/--
info: 'TopComb.hasCompactSupportDuality_on_open' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCompactSupportDuality_on_open

#check TopComb.hasCompactSupportDuality

/--
info: 'TopComb.hasCompactSupportDuality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCompactSupportDuality

#check TopComb.bijective_dualityMap

/--
info: 'TopComb.bijective_dualityMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_dualityMap

#check TopComb.poincareDualityIso

/--
info: 'TopComb.poincareDualityIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poincareDualityIso

#check MetricReconstruction.finite_spinIntegralHomology

/--
info: 'MetricReconstruction.finite_spinIntegralHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finite_spinIntegralHomology

#check MetricReconstruction.isZero_spinCodimensionOneHomology

/--
info: 'MetricReconstruction.isZero_spinCodimensionOneHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_spinCodimensionOneHomology

#check MetricReconstruction.nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree_of_deckCohomology

/--
info: 'MetricReconstruction.nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree_of_deckCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree_of_deckCohomology

#check MetricReconstruction.nsmul3_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree

/--
info: 'MetricReconstruction.nsmul3_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nsmul3_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree

#check MetricReconstruction.tateNegOneOpcyclesIsoTateThreeTopHomology

/--
info: 'MetricReconstruction.tateNegOneOpcyclesIsoTateThreeTopHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.tateNegOneOpcyclesIsoTateThreeTopHomology

#check MetricReconstruction.nsmul_eq_zero_of_isOfFinAddOrder_coinvariants_of_tateNegOne

/--
info: 'MetricReconstruction.nsmul_eq_zero_of_isOfFinAddOrder_coinvariants_of_tateNegOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nsmul_eq_zero_of_isOfFinAddOrder_coinvariants_of_tateNegOne

#check MetricReconstruction.coinvariantHomologyToCoinvariantOpcycles

/--
info: 'MetricReconstruction.coinvariantHomologyToCoinvariantOpcycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.coinvariantHomologyToCoinvariantOpcycles

#check MetricReconstruction.nsmul_eq_zero_of_isOfFinAddOrder_coinvariantHomology_of_tateNegOne

/--
info: 'MetricReconstruction.nsmul_eq_zero_of_isOfFinAddOrder_coinvariantHomology_of_tateNegOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nsmul_eq_zero_of_isOfFinAddOrder_coinvariantHomology_of_tateNegOne

#check MetricReconstruction.exists_spinOrbitPair_even_zero_projection

/--
info: 'MetricReconstruction.exists_spinOrbitPair_even_zero_projection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_spinOrbitPair_even_zero_projection

#check MetricReconstruction.spin_even_orbit_rationalHomology

/--
info: 'MetricReconstruction.spin_even_orbit_rationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.spin_even_orbit_rationalHomology

#check MetricReconstruction.finrank_rotationQuotientSeventhRationalHomology

/--
info: 'MetricReconstruction.finrank_rotationQuotientSeventhRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientSeventhRationalHomology

#check MetricReconstruction.isZero_rotationQuotientEighthRationalHomology

/--
info: 'MetricReconstruction.isZero_rotationQuotientEighthRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientEighthRationalHomology

#check MetricReconstruction.finrank_rotationQuotientNinthRationalHomology

/--
info: 'MetricReconstruction.finrank_rotationQuotientNinthRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientNinthRationalHomology

#check MetricReconstruction.criticalGeodesicSphereRationalHomology_seventh_eighth

/--
info: 'MetricReconstruction.criticalGeodesicSphereRationalHomology_seventh_eighth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalGeodesicSphereRationalHomology_seventh_eighth

#check MetricReconstruction.criticalChordalSphereRationalHomology_seventh_eighth

/--
info: 'MetricReconstruction.criticalChordalSphereRationalHomology_seventh_eighth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalChordalSphereRationalHomology_seventh_eighth

#check MetricReconstruction.finrank_criticalGeodesicSphereRationalHomology_ninth

/--
info: 'MetricReconstruction.finrank_criticalGeodesicSphereRationalHomology_ninth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalGeodesicSphereRationalHomology_ninth

#check MetricReconstruction.finrank_criticalChordalSphereRationalHomology_ninth

/--
info: 'MetricReconstruction.finrank_criticalChordalSphereRationalHomology_ninth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalChordalSphereRationalHomology_ninth

#check MetricReconstruction.exists_dicyclicThreeProduct_embedding_binarySimplexSix

/--
info: 'MetricReconstruction.exists_dicyclicThreeProduct_embedding_binarySimplexSix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_dicyclicThreeProduct_embedding_binarySimplexSix

#check MetricReconstruction.nsmul24_id_rotationQuotientSixSecondHomology_eq_zero

/--
info: 'MetricReconstruction.nsmul24_id_rotationQuotientSixSecondHomology_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nsmul24_id_rotationQuotientSixSecondHomology_eq_zero

#check MetricReconstruction.nsmul8_id_rotationQuotientSixSecondHomology_eq_zero

/--
info: 'MetricReconstruction.nsmul8_id_rotationQuotientSixSecondHomology_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nsmul8_id_rotationQuotientSixSecondHomology_eq_zero

#check MetricReconstruction.subsingleton_quaternionGroup_groupHomology_two

/--
info: 'MetricReconstruction.subsingleton_quaternionGroup_groupHomology_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.subsingleton_quaternionGroup_groupHomology_two

#check MetricReconstruction.groupHomologyTwoProductIso

/--
info: 'MetricReconstruction.groupHomologyTwoProductIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.groupHomologyTwoProductIso

#check MetricReconstruction.rotationQuotientOrientation

/--
info: 'MetricReconstruction.rotationQuotientOrientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientOrientation

#check MetricReconstruction.rotationQuotientPoincareDualityIso

/--
info: 'MetricReconstruction.rotationQuotientPoincareDualityIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientPoincareDualityIso

#check MetricReconstruction.coefficientMultiplicationHomology

/--
info: 'MetricReconstruction.coefficientMultiplicationHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.coefficientMultiplicationHomology

#check MetricReconstruction.rotationQuotientSecondModThreeHomologyLinearEquiv

/--
info: 'MetricReconstruction.rotationQuotientSecondModThreeHomologyLinearEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientSecondModThreeHomologyLinearEquiv

#check MetricReconstruction.rotationQuotientCodimensionThreeKerThreeLinearEquiv

/--
info: 'MetricReconstruction.rotationQuotientCodimensionThreeKerThreeLinearEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientCodimensionThreeKerThreeLinearEquiv

#check MetricReconstruction.criticalGeodesicSphereHomology_add_three_equiv_zmodThree

/--
info: 'MetricReconstruction.criticalGeodesicSphereHomology_add_three_equiv_zmodThree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalGeodesicSphereHomology_add_three_equiv_zmodThree

#check MetricReconstruction.criticalChordalSphereHomology_add_three_equiv_zmodThree

/--
info: 'MetricReconstruction.criticalChordalSphereHomology_add_three_equiv_zmodThree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalChordalSphereHomology_add_three_equiv_zmodThree

#check MetricReconstruction.finite_rotationQuotientCodimensionThreeIntegralHomology

/--
info: 'MetricReconstruction.finite_rotationQuotientCodimensionThreeIntegralHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finite_rotationQuotientCodimensionThreeIntegralHomology

#check MetricReconstruction.rotationQuotientCodimensionThreeHomology_prod_torsion

/--
info: 'MetricReconstruction.rotationQuotientCodimensionThreeHomology_prod_torsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientCodimensionThreeHomology_prod_torsion

#check MetricReconstruction.rotationQuotientCodimensionThreeHomology_equiv_int_prod_zmodThree_of_exponent

/--
info: 'MetricReconstruction.rotationQuotientCodimensionThreeHomology_equiv_int_prod_zmodThree_of_exponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientCodimensionThreeHomology_equiv_int_prod_zmodThree_of_exponent

#check MetricReconstruction.rotationQuotientCodimensionThreeHomology_equiv_int_prod_zmodThree

/--
info: 'MetricReconstruction.rotationQuotientCodimensionThreeHomology_equiv_int_prod_zmodThree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientCodimensionThreeHomology_equiv_int_prod_zmodThree

#check MetricReconstruction.criticalGeodesicSphereCodimensionThreeHomology_equiv_int_prod_zmodThree

/--
info: 'MetricReconstruction.criticalGeodesicSphereCodimensionThreeHomology_equiv_int_prod_zmodThree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalGeodesicSphereCodimensionThreeHomology_equiv_int_prod_zmodThree

#check MetricReconstruction.criticalChordalSphereCodimensionThreeHomology_equiv_int_prod_zmodThree

/--
info: 'MetricReconstruction.criticalChordalSphereCodimensionThreeHomology_equiv_int_prod_zmodThree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalChordalSphereCodimensionThreeHomology_equiv_int_prod_zmodThree

#check TopComb.subsingleton_groupCohomologyTwo_trivial_zmod_of_split_central_extensions

/--
info: 'TopComb.subsingleton_groupCohomologyTwo_trivial_zmod_of_split_central_extensions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_groupCohomologyTwo_trivial_zmod_of_split_central_extensions

#check MetricReconstruction.exists_even_relabelling_pair_fixing_zero_one

/--
info: 'MetricReconstruction.exists_even_relabelling_pair_fixing_zero_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_even_relabelling_pair_fixing_zero_one

#check MetricReconstruction.closure_range_simplexSixCubicGenerator

/--
info: 'MetricReconstruction.closure_range_simplexSixCubicGenerator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.closure_range_simplexSixCubicGenerator

#check MetricReconstruction.rotationQuotientRationalHomologyDualEquiv

/--
info: 'MetricReconstruction.rotationQuotientRationalHomologyDualEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientRationalHomologyDualEquiv

#check MetricReconstruction.rotationQuotientRationalPoincareDualityEquiv

/--
info: 'MetricReconstruction.rotationQuotientRationalPoincareDualityEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientRationalPoincareDualityEquiv

#check MetricReconstruction.finrank_rotationQuotientRationalHomology_eq_compl

/--
info: 'MetricReconstruction.finrank_rotationQuotientRationalHomology_eq_compl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientRationalHomology_eq_compl

#check MetricReconstruction.finite_rotationQuotientRationalHomology

/--
info: 'MetricReconstruction.finite_rotationQuotientRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finite_rotationQuotientRationalHomology

#check MetricReconstruction.rotationQuotientRationalHomologyComplementEquiv

/--
info: 'MetricReconstruction.rotationQuotientRationalHomologyComplementEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientRationalHomologyComplementEquiv

#check MetricReconstruction.isZero_rotationQuotientSixSecondHomology_of_subsingleton_binaryGroupCohomology

/--
info: 'MetricReconstruction.isZero_rotationQuotientSixSecondHomology_of_subsingleton_binaryGroupCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientSixSecondHomology_of_subsingleton_binaryGroupCohomology

#check MetricReconstruction.isZero_rotationQuotientSixSecondHomology_of_split_central_extensions

/--
info: 'MetricReconstruction.isZero_rotationQuotientSixSecondHomology_of_split_central_extensions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientSixSecondHomology_of_split_central_extensions

#check MetricReconstruction.rotationQuotientCodimensionThreeUniversalCoefficientEquiv

/--
info: 'MetricReconstruction.rotationQuotientCodimensionThreeUniversalCoefficientEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientCodimensionThreeUniversalCoefficientEquiv

#check MetricReconstruction.rotationQuotientCodimensionThreeTorsionEquivExt

/--
info: 'MetricReconstruction.rotationQuotientCodimensionThreeTorsionEquivExt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientCodimensionThreeTorsionEquivExt

#check MetricReconstruction.nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree_of_secondHomology

/--
info: 'MetricReconstruction.nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree_of_secondHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree_of_secondHomology

#check MetricReconstruction.nsmul8_eq_zero_of_isOfFinAddOrder_rotationQuotientSixHomology_eighteen

/--
info: 'MetricReconstruction.nsmul8_eq_zero_of_isOfFinAddOrder_rotationQuotientSixHomology_eighteen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nsmul8_eq_zero_of_isOfFinAddOrder_rotationQuotientSixHomology_eighteen

#check MetricReconstruction.nsmul216_id_rotationQuotientSevenSecondHomology_eq_zero

/--
info: 'MetricReconstruction.nsmul216_id_rotationQuotientSevenSecondHomology_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nsmul216_id_rotationQuotientSevenSecondHomology_eq_zero

#check MetricReconstruction.nsmul216_eq_zero_of_isOfFinAddOrder_rotationQuotientSevenHomology_twentyFive

/--
info: 'MetricReconstruction.nsmul216_eq_zero_of_isOfFinAddOrder_rotationQuotientSevenHomology_twentyFive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nsmul216_eq_zero_of_isOfFinAddOrder_rotationQuotientSevenHomology_twentyFive

#check MetricReconstruction.finite_closure_cubicGenerators_and_twice_card_le

/--
info: 'MetricReconstruction.finite_closure_cubicGenerators_and_twice_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finite_closure_cubicGenerators_and_twice_card_le

#check MetricReconstruction.exists_section_spinSimplexSix_of_central_kernel_pow_two

/--
info: 'MetricReconstruction.exists_section_spinSimplexSix_of_central_kernel_pow_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_section_spinSimplexSix_of_central_kernel_pow_two

#check MetricReconstruction.isZero_rotationQuotientSixSecondHomology

/--
info: 'MetricReconstruction.isZero_rotationQuotientSixSecondHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientSixSecondHomology

#check MetricReconstruction.isZero_criticalGeodesicSixSphereHomology_nine

/--
info: 'MetricReconstruction.isZero_criticalGeodesicSixSphereHomology_nine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalGeodesicSixSphereHomology_nine

#check MetricReconstruction.isZero_criticalChordalSixSphereHomology_nine

/--
info: 'MetricReconstruction.isZero_criticalChordalSixSphereHomology_nine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalChordalSixSphereHomology_nine

#check MetricReconstruction.finrank_rotationQuotientCodimensionThreeIntegralHomology_of_ge_four

/--
info: 'MetricReconstruction.finrank_rotationQuotientCodimensionThreeIntegralHomology_of_ge_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientCodimensionThreeIntegralHomology_of_ge_four

#check MetricReconstruction.rationalCupDecomposables

/--
info: 'MetricReconstruction.rationalCupDecomposables' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rationalCupDecomposables

#check MetricReconstruction.cup_ne_zero_of_indecomposable_of_ne

/--
info: 'MetricReconstruction.cup_ne_zero_of_indecomposable_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cup_ne_zero_of_indecomposable_of_ne

#check MetricReconstruction.cup_square_ne_zero_of_even_indecomposable

/--
info: 'MetricReconstruction.cup_square_ne_zero_of_even_indecomposable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cup_square_ne_zero_of_even_indecomposable

#check MetricReconstruction.rotationQuotientSixHomology_eighteen_equiv_int

/--
info: 'MetricReconstruction.rotationQuotientSixHomology_eighteen_equiv_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientSixHomology_eighteen_equiv_int

#check MetricReconstruction.criticalGeodesicSixSphereHomology_twentyFive_equiv_int

/--
info: 'MetricReconstruction.criticalGeodesicSixSphereHomology_twentyFive_equiv_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalGeodesicSixSphereHomology_twentyFive_equiv_int

#check MetricReconstruction.criticalChordalSixSphereHomology_twentyFive_equiv_int

/--
info: 'MetricReconstruction.criticalChordalSixSphereHomology_twentyFive_equiv_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalChordalSixSphereHomology_twentyFive_equiv_int

#check MetricReconstruction.finrank_rotationQuotientThirdIntegralHomology

/--
info: 'MetricReconstruction.finrank_rotationQuotientThirdIntegralHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientThirdIntegralHomology

#check MetricReconstruction.exists_quotientHomology_surjection_groupHomology

/--
info: 'MetricReconstruction.exists_quotientHomology_surjection_groupHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_quotientHomology_surjection_groupHomology

#check MetricReconstruction.exists_rotationQuotientThirdHomology_surjection_binaryGroup

/--
info: 'MetricReconstruction.exists_rotationQuotientThirdHomology_surjection_binaryGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_rotationQuotientThirdHomology_surjection_binaryGroup

#check MetricReconstruction.spinFiveEvenQuaternionMatrixEquiv

/--
info: 'MetricReconstruction.spinFiveEvenQuaternionMatrixEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.spinFiveEvenQuaternionMatrixEquiv

#check MetricReconstruction.spinFiveEvenQuaternionMatrixEquiv_reverse

/--
info: 'MetricReconstruction.spinFiveEvenQuaternionMatrixEquiv_reverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.spinFiveEvenQuaternionMatrixEquiv_reverse

#check MetricReconstruction.spinFiveContinuousMulEquivQuaternionUnitary

/--
info: 'MetricReconstruction.spinFiveContinuousMulEquivQuaternionUnitary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.spinFiveContinuousMulEquivQuaternionUnitary

#check MetricReconstruction.spinFiveIntegralHomologyIsoQuaternionSphere

/--
info: 'MetricReconstruction.spinFiveIntegralHomologyIsoQuaternionSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.spinFiveIntegralHomologyIsoQuaternionSphere

#check MetricReconstruction.spinFiveThirdIntegralHomologyIso

/--
info: 'MetricReconstruction.spinFiveThirdIntegralHomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.spinFiveThirdIntegralHomologyIso

#check MetricReconstruction.isZero_spinFiveFourthIntegralHomology

/--
info: 'MetricReconstruction.isZero_spinFiveFourthIntegralHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_spinFiveFourthIntegralHomology

#check MetricReconstruction.factorial_nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientThirdHomology

/--
info: 'MetricReconstruction.factorial_nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientThirdHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.factorial_nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientThirdHomology

#check MetricReconstruction.addOrderOf_rotationQuotientFourThirdHomology_dvd

/--
info: 'MetricReconstruction.addOrderOf_rotationQuotientFourThirdHomology_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.addOrderOf_rotationQuotientFourThirdHomology_dvd

#check MetricReconstruction.nsmul720_id_rotationQuotientFourFourthHomology_eq_zero

/--
info: 'MetricReconstruction.nsmul720_id_rotationQuotientFourFourthHomology_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nsmul720_id_rotationQuotientFourFourthHomology_eq_zero

#check MetricReconstruction.rotationQuotientThirdHomology_prod_torsion

/--
info: 'MetricReconstruction.rotationQuotientThirdHomology_prod_torsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientThirdHomology_prod_torsion

#check MetricReconstruction.finite_rotationQuotientThirdHomology_torsion

/--
info: 'MetricReconstruction.finite_rotationQuotientThirdHomology_torsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finite_rotationQuotientThirdHomology_torsion

#check MetricReconstruction.finrank_rotationQuotientNineTwelfthRationalHomology

/--
info: 'MetricReconstruction.finrank_rotationQuotientNineTwelfthRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientNineTwelfthRationalHomology

#check MetricReconstruction.isZero_rotationQuotientEightTwelfthRationalHomology

/--
info: 'MetricReconstruction.isZero_rotationQuotientEightTwelfthRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientEightTwelfthRationalHomology

#check MetricReconstruction.finrank_criticalGeodesicNineSphereRationalHomology_twentyTwo

/--
info: 'MetricReconstruction.finrank_criticalGeodesicNineSphereRationalHomology_twentyTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalGeodesicNineSphereRationalHomology_twentyTwo

#check MetricReconstruction.finrank_criticalChordalNineSphereRationalHomology_twentyTwo

/--
info: 'MetricReconstruction.finrank_criticalChordalNineSphereRationalHomology_twentyTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalChordalNineSphereRationalHomology_twentyTwo

#check MetricReconstruction.finrank_rotationQuotientTenthRationalHomology_bounds

/--
info: 'MetricReconstruction.finrank_rotationQuotientTenthRationalHomology_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientTenthRationalHomology_bounds

#check MetricReconstruction.finrank_rotationQuotientTenthEleventhRationalHomology_of_eight

/--
info: 'MetricReconstruction.finrank_rotationQuotientTenthEleventhRationalHomology_of_eight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientTenthEleventhRationalHomology_of_eight

#check MetricReconstruction.finiteCWType_simplexRotationQuotient

/--
info: 'MetricReconstruction.finiteCWType_simplexRotationQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finiteCWType_simplexRotationQuotient

#check MetricReconstruction.finite_rotationQuotientIntegralHomology

/--
info: 'MetricReconstruction.finite_rotationQuotientIntegralHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finite_rotationQuotientIntegralHomology

#check MetricReconstruction.rotationQuotientCodimensionThreeHomology_equiv_int_prod_ext

/--
info: 'MetricReconstruction.rotationQuotientCodimensionThreeHomology_equiv_int_prod_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientCodimensionThreeHomology_equiv_int_prod_ext

#check MetricReconstruction.rotationQuotientCodimensionThreeHomology_equiv_int_of_isZero_secondHomology

/--
info: 'MetricReconstruction.rotationQuotientCodimensionThreeHomology_equiv_int_of_isZero_secondHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientCodimensionThreeHomology_equiv_int_of_isZero_secondHomology

#check MetricReconstruction.finite_spinNine

/--
info: 'MetricReconstruction.finite_spinNine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finite_spinNine

#check MetricReconstruction.finrank_spinNineRationalHomology_le

/--
info: 'MetricReconstruction.finrank_spinNineRationalHomology_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_spinNineRationalHomology_le

#check MetricReconstruction.finrank_spinNineRationalHomology_eq_compl

/--
info: 'MetricReconstruction.finrank_spinNineRationalHomology_eq_compl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_spinNineRationalHomology_eq_compl

#check MetricReconstruction.finrank_spinNineRationalHomology

/--
info: 'MetricReconstruction.finrank_spinNineRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_spinNineRationalHomology

#check MetricReconstruction.finrank_rotationQuotientEightRationalHomology

/--
info: 'MetricReconstruction.finrank_rotationQuotientEightRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientEightRationalHomology

#check MetricReconstruction.finrank_criticalGeodesicEightSphereRationalHomology

/--
info: 'MetricReconstruction.finrank_criticalGeodesicEightSphereRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalGeodesicEightSphereRationalHomology

#check MetricReconstruction.finrank_criticalChordalEightSphereRationalHomology

/--
info: 'MetricReconstruction.finrank_criticalChordalEightSphereRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalChordalEightSphereRationalHomology

#check MetricReconstruction.finrank_rotationQuotientTenthEleventhRationalHomology

/--
info: 'MetricReconstruction.finrank_rotationQuotientTenthEleventhRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientTenthEleventhRationalHomology

#check MetricReconstruction.finrank_criticalGeodesicSphereRationalHomology_tenth_eleventh

/--
info: 'MetricReconstruction.finrank_criticalGeodesicSphereRationalHomology_tenth_eleventh' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalGeodesicSphereRationalHomology_tenth_eleventh

#check MetricReconstruction.finrank_criticalChordalSphereRationalHomology_tenth_eleventh

/--
info: 'MetricReconstruction.finrank_criticalChordalSphereRationalHomology_tenth_eleventh' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalChordalSphereRationalHomology_tenth_eleventh

#check MetricReconstruction.cup_not_primitive_of_primitive

/--
info: 'MetricReconstruction.cup_not_primitive_of_primitive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cup_not_primitive_of_primitive

#check MetricReconstruction.exists_spinTransfer_factorial

/--
info: 'MetricReconstruction.exists_spinTransfer_factorial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_spinTransfer_factorial

#check MetricReconstruction.swap_cross_pair

/--
info: 'MetricReconstruction.swap_cross_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.swap_cross_pair

#check MetricReconstruction.exists_even_relabelling_pair_fixing_zero_one_general

/--
info: 'MetricReconstruction.exists_even_relabelling_pair_fixing_zero_one_general' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_even_relabelling_pair_fixing_zero_one_general

#check MetricReconstruction.simplexCubicGenerator_cube

/--
info: 'MetricReconstruction.simplexCubicGenerator_cube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.simplexCubicGenerator_cube

#check MetricReconstruction.simplexCubicGenerator_pair_sq

/--
info: 'MetricReconstruction.simplexCubicGenerator_pair_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.simplexCubicGenerator_pair_sq

#check MetricReconstruction.exists_simplexCubicGenerator_pair_conj

/--
info: 'MetricReconstruction.exists_simplexCubicGenerator_pair_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_simplexCubicGenerator_pair_conj

#check MetricReconstruction.closure_range_simplexCubicGenerator

/--
info: 'MetricReconstruction.closure_range_simplexCubicGenerator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.closure_range_simplexCubicGenerator

#check MetricReconstruction.exists_even_relabelling_swap_zero_one_fixing_cubic_vertices

/--
info: 'MetricReconstruction.exists_even_relabelling_swap_zero_one_fixing_cubic_vertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_even_relabelling_swap_zero_one_fixing_cubic_vertices

#check MetricReconstruction.mem_closure_even_involutions_fixing_cubic_vertex

/--
info: 'MetricReconstruction.mem_closure_even_involutions_fixing_cubic_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.mem_closure_even_involutions_fixing_cubic_vertex

#check MetricReconstruction.exists_cubic_lift_reversed

/--
info: 'MetricReconstruction.exists_cubic_lift_reversed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_cubic_lift_reversed

#check MetricReconstruction.simplexCubicGenerator_conj_inv

/--
info: 'MetricReconstruction.simplexCubicGenerator_conj_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.simplexCubicGenerator_conj_inv

#check MetricReconstruction.spinSimplexAlternatingProjection_surjective

/--
info: 'MetricReconstruction.spinSimplexAlternatingProjection_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.spinSimplexAlternatingProjection_surjective

#check MetricReconstruction.spinSimplex_sq_of_projection_cubic_pair

/--
info: 'MetricReconstruction.spinSimplex_sq_of_projection_cubic_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.spinSimplex_sq_of_projection_cubic_pair

#check MetricReconstruction.spinSimplexAlternatingProjection_ker_le_center

/--
info: 'MetricReconstruction.spinSimplexAlternatingProjection_ker_le_center' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.spinSimplexAlternatingProjection_ker_le_center

#check MetricReconstruction.surjective_alternatingProjection_of_cubic_lifts

/--
info: 'MetricReconstruction.surjective_alternatingProjection_of_cubic_lifts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.surjective_alternatingProjection_of_cubic_lifts

#check MetricReconstruction.exists_section_spinSimplex_of_cubic_lifts

/--
info: 'MetricReconstruction.exists_section_spinSimplex_of_cubic_lifts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_section_spinSimplex_of_cubic_lifts

#check MetricReconstruction.exists_section_spinSimplex_of_central_kernel_pow_two

/--
info: 'MetricReconstruction.exists_section_spinSimplex_of_central_kernel_pow_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_section_spinSimplex_of_central_kernel_pow_two

#check MetricReconstruction.exists_section_spinSimplex_of_central_kernel_odd

/--
info: 'MetricReconstruction.exists_section_spinSimplex_of_central_kernel_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_section_spinSimplex_of_central_kernel_odd

#check MetricReconstruction.surjective_nsmul_rotationQuotientSecondHomology_of_split_central_extensions

/--
info: 'MetricReconstruction.surjective_nsmul_rotationQuotientSecondHomology_of_split_central_extensions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.surjective_nsmul_rotationQuotientSecondHomology_of_split_central_extensions

#check MetricReconstruction.ordCompl_nsmul_id_rotationQuotientSecondHomology_eq_zero_of_split_central_extensions

/--
info: 'MetricReconstruction.ordCompl_nsmul_id_rotationQuotientSecondHomology_eq_zero_of_split_central_extensions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.ordCompl_nsmul_id_rotationQuotientSecondHomology_eq_zero_of_split_central_extensions

#check MetricReconstruction.ordCompl_two_nsmul_id_rotationQuotientSecondHomology_eq_zero_of_split_central_extensions

/--
info: 'MetricReconstruction.ordCompl_two_nsmul_id_rotationQuotientSecondHomology_eq_zero_of_split_central_extensions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.ordCompl_two_nsmul_id_rotationQuotientSecondHomology_eq_zero_of_split_central_extensions

#check MetricReconstruction.isZero_rotationQuotientSecondHomology_of_annihilator_of_split_central_extensions

/--
info: 'MetricReconstruction.isZero_rotationQuotientSecondHomology_of_annihilator_of_split_central_extensions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientSecondHomology_of_annihilator_of_split_central_extensions

#check MetricReconstruction.isZero_rotationQuotientSecondHomology_of_split_central_extensions_all_primes

/--
info: 'MetricReconstruction.isZero_rotationQuotientSecondHomology_of_split_central_extensions_all_primes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientSecondHomology_of_split_central_extensions_all_primes

#check MetricReconstruction.rotationQuotientCodimensionThreeHomology_equiv_int_of_split_central_extensions_all_primes

/--
info: 'MetricReconstruction.rotationQuotientCodimensionThreeHomology_equiv_int_of_split_central_extensions_all_primes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientCodimensionThreeHomology_equiv_int_of_split_central_extensions_all_primes

#check MetricReconstruction.isZero_criticalGeodesicSphereHomology_add_three_of_split_central_extensions_all_primes

/--
info: 'MetricReconstruction.isZero_criticalGeodesicSphereHomology_add_three_of_split_central_extensions_all_primes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalGeodesicSphereHomology_add_three_of_split_central_extensions_all_primes

#check MetricReconstruction.isZero_criticalChordalSphereHomology_add_three_of_split_central_extensions_all_primes

/--
info: 'MetricReconstruction.isZero_criticalChordalSphereHomology_add_three_of_split_central_extensions_all_primes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalChordalSphereHomology_add_three_of_split_central_extensions_all_primes

#check MetricReconstruction.criticalGeodesicSphereCodimensionThreeHomology_equiv_int_of_split_central_extensions_all_primes

/--
info: 'MetricReconstruction.criticalGeodesicSphereCodimensionThreeHomology_equiv_int_of_split_central_extensions_all_primes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalGeodesicSphereCodimensionThreeHomology_equiv_int_of_split_central_extensions_all_primes

#check MetricReconstruction.criticalChordalSphereCodimensionThreeHomology_equiv_int_of_split_central_extensions_all_primes

/--
info: 'MetricReconstruction.criticalChordalSphereCodimensionThreeHomology_equiv_int_of_split_central_extensions_all_primes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalChordalSphereCodimensionThreeHomology_equiv_int_of_split_central_extensions_all_primes

#check MetricReconstruction.binarySimplexCentralExtensionsSplit_of_six_le

/--
info: 'MetricReconstruction.binarySimplexCentralExtensionsSplit_of_six_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.binarySimplexCentralExtensionsSplit_of_six_le

#check MetricReconstruction.isZero_rotationQuotientSecondHomology_of_six_le

/--
info: 'MetricReconstruction.isZero_rotationQuotientSecondHomology_of_six_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientSecondHomology_of_six_le

#check MetricReconstruction.isZero_criticalGeodesicSphereHomology_add_three_of_six_le

/--
info: 'MetricReconstruction.isZero_criticalGeodesicSphereHomology_add_three_of_six_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalGeodesicSphereHomology_add_three_of_six_le

#check MetricReconstruction.isZero_criticalChordalSphereHomology_add_three_of_six_le

/--
info: 'MetricReconstruction.isZero_criticalChordalSphereHomology_add_three_of_six_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalChordalSphereHomology_add_three_of_six_le

#check MetricReconstruction.rotationQuotientCodimensionThreeHomology_equiv_int_of_six_le

/--
info: 'MetricReconstruction.rotationQuotientCodimensionThreeHomology_equiv_int_of_six_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientCodimensionThreeHomology_equiv_int_of_six_le

#check MetricReconstruction.criticalGeodesicSphereCodimensionThreeHomology_equiv_int_of_six_le

/--
info: 'MetricReconstruction.criticalGeodesicSphereCodimensionThreeHomology_equiv_int_of_six_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalGeodesicSphereCodimensionThreeHomology_equiv_int_of_six_le

#check MetricReconstruction.criticalChordalSphereCodimensionThreeHomology_equiv_int_of_six_le

/--
info: 'MetricReconstruction.criticalChordalSphereCodimensionThreeHomology_equiv_int_of_six_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalChordalSphereCodimensionThreeHomology_equiv_int_of_six_le

#check MetricReconstruction.isZero_rotationQuotientSecondHomology_coefficients

/--
info: 'MetricReconstruction.isZero_rotationQuotientSecondHomology_coefficients' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientSecondHomology_coefficients

#check MetricReconstruction.isZero_rotationQuotientCodimensionTwoHomology_coefficients

/--
info: 'MetricReconstruction.isZero_rotationQuotientCodimensionTwoHomology_coefficients' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientCodimensionTwoHomology_coefficients

#check MetricReconstruction.rotationQuotientCodimensionTwoHomology_equiv_threeTorsion

/--
info: 'MetricReconstruction.rotationQuotientCodimensionTwoHomology_equiv_threeTorsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientCodimensionTwoHomology_equiv_threeTorsion

#check MetricReconstruction.isZero_spinFourthIntegralHomology

/--
info: 'MetricReconstruction.isZero_spinFourthIntegralHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_spinFourthIntegralHomology

#check MetricReconstruction.factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero

/--
info: 'MetricReconstruction.factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero

#check MetricReconstruction.finite_rotationQuotientFourthHomology

/--
info: 'MetricReconstruction.finite_rotationQuotientFourthHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finite_rotationQuotientFourthHomology

#check MetricReconstruction.factorial_nsmul_eq_zero_of_isOfFinAddOrder_criticalGeodesicSphereHomology_add_four

/--
info: 'MetricReconstruction.factorial_nsmul_eq_zero_of_isOfFinAddOrder_criticalGeodesicSphereHomology_add_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.factorial_nsmul_eq_zero_of_isOfFinAddOrder_criticalGeodesicSphereHomology_add_four

#check MetricReconstruction.factorial_nsmul_eq_zero_of_isOfFinAddOrder_criticalChordalSphereHomology_add_four

/--
info: 'MetricReconstruction.factorial_nsmul_eq_zero_of_isOfFinAddOrder_criticalChordalSphereHomology_add_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.factorial_nsmul_eq_zero_of_isOfFinAddOrder_criticalChordalSphereHomology_add_four

#check MetricReconstruction.factorial_nsmul_id_criticalGeodesicSphereHomology_add_five_eq_zero

/--
info: 'MetricReconstruction.factorial_nsmul_id_criticalGeodesicSphereHomology_add_five_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.factorial_nsmul_id_criticalGeodesicSphereHomology_add_five_eq_zero

#check MetricReconstruction.factorial_nsmul_id_criticalChordalSphereHomology_add_five_eq_zero

/--
info: 'MetricReconstruction.factorial_nsmul_id_criticalChordalSphereHomology_add_five_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.factorial_nsmul_id_criticalChordalSphereHomology_add_five_eq_zero

#check MetricReconstruction.rotationQuotientFourthCohomologyEquivThirdTorsionExt

/--
info: 'MetricReconstruction.rotationQuotientFourthCohomologyEquivThirdTorsionExt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientFourthCohomologyEquivThirdTorsionExt

#check MetricReconstruction.rotationQuotientCodimensionFourHomologyEquivThirdTorsionExt

/--
info: 'MetricReconstruction.rotationQuotientCodimensionFourHomologyEquivThirdTorsionExt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientCodimensionFourHomologyEquivThirdTorsionExt

#check MetricReconstruction.factorial_nsmul_id_rotationQuotientCodimensionFourHomology_eq_zero

/--
info: 'MetricReconstruction.factorial_nsmul_id_rotationQuotientCodimensionFourHomology_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.factorial_nsmul_id_rotationQuotientCodimensionFourHomology_eq_zero

#check MetricReconstruction.subsingleton_ratCoh_of_primitive_obstruction

/--
info: 'MetricReconstruction.subsingleton_ratCoh_of_primitive_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.subsingleton_ratCoh_of_primitive_obstruction

#check MetricReconstruction.singularHomologyMap_zero_eq_of_pathConnected

/--
info: 'MetricReconstruction.singularHomologyMap_zero_eq_of_pathConnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.singularHomologyMap_zero_eq_of_pathConnected

#check MetricReconstruction.singularHomologyMap_prod_eq_of_factor_maps

/--
info: 'MetricReconstruction.singularHomologyMap_prod_eq_of_factor_maps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.singularHomologyMap_prod_eq_of_factor_maps

#check MetricReconstruction.finite_finrank_fieldHomology_mayerVietoris_of_equal_inclusions

/--
info: 'MetricReconstruction.finite_finrank_fieldHomology_mayerVietoris_of_equal_inclusions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finite_finrank_fieldHomology_mayerVietoris_of_equal_inclusions

#check MetricReconstruction.finite_finrank_spinOrbit_of_isZero_previous

/--
info: 'MetricReconstruction.finite_finrank_spinOrbit_of_isZero_previous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finite_finrank_spinOrbit_of_isZero_previous

#check MetricReconstruction.finite_spinTen

/--
info: 'MetricReconstruction.finite_spinTen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finite_spinTen

#check MetricReconstruction.finrank_spinTenRationalHomology

/--
info: 'MetricReconstruction.finrank_spinTenRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_spinTenRationalHomology

#check MetricReconstruction.finrank_rotationQuotientNineRationalHomology

/--
info: 'MetricReconstruction.finrank_rotationQuotientNineRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientNineRationalHomology

#check MetricReconstruction.finrank_criticalGeodesicNineSphereRationalHomology

/--
info: 'MetricReconstruction.finrank_criticalGeodesicNineSphereRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalGeodesicNineSphereRationalHomology

#check MetricReconstruction.finrank_criticalChordalNineSphereRationalHomology

/--
info: 'MetricReconstruction.finrank_criticalChordalNineSphereRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalChordalNineSphereRationalHomology

#check MetricReconstruction.epi_homologyMap_spinOrbitFibreInclusion

/--
info: 'MetricReconstruction.epi_homologyMap_spinOrbitFibreInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.epi_homologyMap_spinOrbitFibreInclusion

#check MetricReconstruction.isZero_rotationQuotientTwelfthRationalHomology

/--
info: 'MetricReconstruction.isZero_rotationQuotientTwelfthRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientTwelfthRationalHomology

#check MetricReconstruction.isZero_criticalGeodesicSphereRationalHomology_twelfth

/--
info: 'MetricReconstruction.isZero_criticalGeodesicSphereRationalHomology_twelfth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalGeodesicSphereRationalHomology_twelfth

#check MetricReconstruction.isZero_criticalChordalSphereRationalHomology_twelfth

/--
info: 'MetricReconstruction.isZero_criticalChordalSphereRationalHomology_twelfth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_criticalChordalSphereRationalHomology_twelfth

#check MetricReconstruction.finrank_rotationQuotientThirteenthRationalHomology

/--
info: 'MetricReconstruction.finrank_rotationQuotientThirteenthRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientThirteenthRationalHomology

#check MetricReconstruction.finrank_criticalGeodesicSphereRationalHomology_thirteenth

/--
info: 'MetricReconstruction.finrank_criticalGeodesicSphereRationalHomology_thirteenth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalGeodesicSphereRationalHomology_thirteenth

#check MetricReconstruction.finrank_criticalChordalSphereRationalHomology_thirteenth

/--
info: 'MetricReconstruction.finrank_criticalChordalSphereRationalHomology_thirteenth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalChordalSphereRationalHomology_thirteenth

#check MetricReconstruction.sphereJoinHomologySuccIsoCoefficients

/--
info: 'MetricReconstruction.sphereJoinHomologySuccIsoCoefficients' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.sphereJoinHomologySuccIsoCoefficients

#check MetricReconstruction.criticalGeodesicSphereHomologySuccIsoCoefficients

/--
info: 'MetricReconstruction.criticalGeodesicSphereHomologySuccIsoCoefficients' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalGeodesicSphereHomologySuccIsoCoefficients

#check MetricReconstruction.criticalChordalSphereHomologySuccIsoCoefficients

/--
info: 'MetricReconstruction.criticalChordalSphereHomologySuccIsoCoefficients' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalChordalSphereHomologySuccIsoCoefficients

#check MetricReconstruction.rotationQuotientCodimensionFourHomologyEquivThirdTorsion

/--
info: 'MetricReconstruction.rotationQuotientCodimensionFourHomologyEquivThirdTorsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientCodimensionFourHomologyEquivThirdTorsion

#check MetricReconstruction.criticalGeodesicSphereCodimensionFourHomologyEquivThirdTorsion

/--
info: 'MetricReconstruction.criticalGeodesicSphereCodimensionFourHomologyEquivThirdTorsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalGeodesicSphereCodimensionFourHomologyEquivThirdTorsion

#check MetricReconstruction.criticalChordalSphereCodimensionFourHomologyEquivThirdTorsion

/--
info: 'MetricReconstruction.criticalChordalSphereCodimensionFourHomologyEquivThirdTorsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalChordalSphereCodimensionFourHomologyEquivThirdTorsion

#check MetricReconstruction.tateOpcyclesZeroIsoTateCyclesThree

/--
info: 'MetricReconstruction.tateOpcyclesZeroIsoTateCyclesThree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.tateOpcyclesZeroIsoTateCyclesThree

#check MetricReconstruction.coinvariantFourthHomologyIsoGroupHomology

/--
info: 'MetricReconstruction.coinvariantFourthHomologyIsoGroupHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.coinvariantFourthHomologyIsoGroupHomology

#check MetricReconstruction.rotationQuotientFourthHomologyIsoBinaryGroup

/--
info: 'MetricReconstruction.rotationQuotientFourthHomologyIsoBinaryGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientFourthHomologyIsoBinaryGroup

#check MetricReconstruction.div_orderOf_factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero

/--
info: 'MetricReconstruction.div_orderOf_factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.div_orderOf_factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero

#check MetricReconstruction.div_prime_factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero

/--
info: 'MetricReconstruction.div_prime_factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.div_prime_factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero

#check MetricReconstruction.injective_prime_nsmul_rotationQuotientFourthHomology_of_not_sq_dvd

/--
info: 'MetricReconstruction.injective_prime_nsmul_rotationQuotientFourthHomology_of_not_sq_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.injective_prime_nsmul_rotationQuotientFourthHomology_of_not_sq_dvd

#check MetricReconstruction.div_eight_factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero

/--
info: 'MetricReconstruction.div_eight_factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.div_eight_factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero

#check MetricReconstruction.nsmul6_id_rotationQuotientFourFourthHomology_eq_zero

/--
info: 'MetricReconstruction.nsmul6_id_rotationQuotientFourFourthHomology_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nsmul6_id_rotationQuotientFourFourthHomology_eq_zero

#check MetricReconstruction.nsmul6_id_rotationQuotientFiveFourthHomology_eq_zero

/--
info: 'MetricReconstruction.nsmul6_id_rotationQuotientFiveFourthHomology_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nsmul6_id_rotationQuotientFiveFourthHomology_eq_zero

#check MetricReconstruction.exists_tateNegOneOpcyclesThree_embedding_groupHomology

/--
info: 'MetricReconstruction.exists_tateNegOneOpcyclesThree_embedding_groupHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_tateNegOneOpcyclesThree_embedding_groupHomology

#check MetricReconstruction.nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientThirdHomology_of_deckHomology

/--
info: 'MetricReconstruction.nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientThirdHomology_of_deckHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientThirdHomology_of_deckHomology

#check MetricReconstruction.exists_spinOrbit_rational_wang_ranks

/--
info: 'MetricReconstruction.exists_spinOrbit_rational_wang_ranks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_spinOrbit_rational_wang_ranks

#check MetricReconstruction.finrank_spinElevenRationalHomology

/--
info: 'MetricReconstruction.finrank_spinElevenRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_spinElevenRationalHomology

#check MetricReconstruction.finrank_rotationQuotientTenRationalHomology

/--
info: 'MetricReconstruction.finrank_rotationQuotientTenRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientTenRationalHomology

#check MetricReconstruction.finrank_criticalGeodesicTenSphereRationalHomology

/--
info: 'MetricReconstruction.finrank_criticalGeodesicTenSphereRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalGeodesicTenSphereRationalHomology

#check MetricReconstruction.finrank_criticalChordalTenSphereRationalHomology

/--
info: 'MetricReconstruction.finrank_criticalChordalTenSphereRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalChordalTenSphereRationalHomology

#check MetricReconstruction.SpinElevenRanks.betti_eq_of_wang_duality_factors

/--
info: 'MetricReconstruction.SpinElevenRanks.betti_eq_of_wang_duality_factors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.SpinElevenRanks.betti_eq_of_wang_duality_factors

#check MetricReconstruction.spinRationalMul

/--
info: 'MetricReconstruction.spinRationalMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.spinRationalMul

#check MetricReconstruction.spinRationalMul_left

/--
info: 'MetricReconstruction.spinRationalMul_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.spinRationalMul_left

#check MetricReconstruction.spinRationalMul_right

/--
info: 'MetricReconstruction.spinRationalMul_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.spinRationalMul_right

#check MetricReconstruction.finite_spinElevenRationalHomology

/--
info: 'MetricReconstruction.finite_spinElevenRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finite_spinElevenRationalHomology

#check MetricReconstruction.exists_spinEleven_nonzero_primitive

/--
info: 'MetricReconstruction.exists_spinEleven_nonzero_primitive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_spinEleven_nonzero_primitive

#check MetricReconstruction.rationalCupDecomposables_spinEleven_ten_eq_top

/--
info: 'MetricReconstruction.rationalCupDecomposables_spinEleven_ten_eq_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rationalCupDecomposables_spinEleven_ten_eq_top

#check MetricReconstruction.exists_finrank_fieldHomology_add_of_cup_exact

/--
info: 'MetricReconstruction.exists_finrank_fieldHomology_add_of_cup_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_finrank_fieldHomology_add_of_cup_exact

#check MetricReconstruction.exists_finrank_fieldHomology_add_of_nonzero_primitive

/--
info: 'MetricReconstruction.exists_finrank_fieldHomology_add_of_nonzero_primitive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_finrank_fieldHomology_add_of_nonzero_primitive

#check MetricReconstruction.finrank_rotationQuotientFourteenthRationalHomology

/--
info: 'MetricReconstruction.finrank_rotationQuotientFourteenthRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientFourteenthRationalHomology

#check MetricReconstruction.finrank_criticalGeodesicSphereRationalHomology_fourteenth

/--
info: 'MetricReconstruction.finrank_criticalGeodesicSphereRationalHomology_fourteenth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalGeodesicSphereRationalHomology_fourteenth

#check MetricReconstruction.finrank_criticalChordalSphereRationalHomology_fourteenth

/--
info: 'MetricReconstruction.finrank_criticalChordalSphereRationalHomology_fourteenth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalChordalSphereRationalHomology_fourteenth

#check MetricReconstruction.surjective_pull_of_surjective_pull_add_of_primitive

/--
info: 'MetricReconstruction.surjective_pull_of_surjective_pull_add_of_primitive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.surjective_pull_of_surjective_pull_add_of_primitive

#check MetricReconstruction.spinTwelveBetti

/--
info: 'MetricReconstruction.spinTwelveBetti' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.spinTwelveBetti

#check MetricReconstruction.finrank_spinTwelveRationalHomology

/--
info: 'MetricReconstruction.finrank_spinTwelveRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_spinTwelveRationalHomology

#check MetricReconstruction.finrank_rotationQuotientElevenRationalHomology

/--
info: 'MetricReconstruction.finrank_rotationQuotientElevenRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_rotationQuotientElevenRationalHomology

#check MetricReconstruction.finrank_criticalGeodesicElevenSphereRationalHomology

/--
info: 'MetricReconstruction.finrank_criticalGeodesicElevenSphereRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalGeodesicElevenSphereRationalHomology

#check MetricReconstruction.finrank_criticalChordalElevenSphereRationalHomology

/--
info: 'MetricReconstruction.finrank_criticalChordalElevenSphereRationalHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finrank_criticalChordalElevenSphereRationalHomology

#check MetricReconstruction.isZero_rotationQuotientThreeSecondHomology_coefficients

/--
info: 'MetricReconstruction.isZero_rotationQuotientThreeSecondHomology_coefficients' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientThreeSecondHomology_coefficients

#check MetricReconstruction.isZero_rotationQuotientThreeFourthHomology_coefficients

/--
info: 'MetricReconstruction.isZero_rotationQuotientThreeFourthHomology_coefficients' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isZero_rotationQuotientThreeFourthHomology_coefficients

#check MetricReconstruction.rotationQuotientSecondHomology_equiv_quotSMulTopThree

/--
info: 'MetricReconstruction.rotationQuotientSecondHomology_equiv_quotSMulTopThree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rotationQuotientSecondHomology_equiv_quotSMulTopThree

#check MetricReconstruction.criticalGeodesicSphereHomology_add_three_equiv_quotSMulTopThree

/--
info: 'MetricReconstruction.criticalGeodesicSphereHomology_add_three_equiv_quotSMulTopThree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalGeodesicSphereHomology_add_three_equiv_quotSMulTopThree

#check MetricReconstruction.criticalChordalSphereHomology_add_three_equiv_quotSMulTopThree

/--
info: 'MetricReconstruction.criticalChordalSphereHomology_add_three_equiv_quotSMulTopThree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalChordalSphereHomology_add_three_equiv_quotSMulTopThree

#check MetricReconstruction.criticalGeodesicSphereCodimensionTwoHomology_equiv_threeTorsion

/--
info: 'MetricReconstruction.criticalGeodesicSphereCodimensionTwoHomology_equiv_threeTorsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalGeodesicSphereCodimensionTwoHomology_equiv_threeTorsion

#check MetricReconstruction.criticalChordalSphereCodimensionTwoHomology_equiv_threeTorsion

/--
info: 'MetricReconstruction.criticalChordalSphereCodimensionTwoHomology_equiv_threeTorsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.criticalChordalSphereCodimensionTwoHomology_equiv_threeTorsion

#check MetricReconstruction.exists_cup_of_primitive_cup_eq_zero

/--
info: 'MetricReconstruction.exists_cup_of_primitive_cup_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_cup_of_primitive_cup_eq_zero

#check MetricReconstruction.cup_primitive_twice_eq_zero

/--
info: 'MetricReconstruction.cup_primitive_twice_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.cup_primitive_twice_eq_zero

#check MetricReconstruction.rationalHomologyMap_eq_zero_of_decomposable

/--
info: 'MetricReconstruction.rationalHomologyMap_eq_zero_of_decomposable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rationalHomologyMap_eq_zero_of_decomposable

#check MetricReconstruction.finite_finrank_spinOrbit_of_decomposable

/--
info: 'MetricReconstruction.finite_finrank_spinOrbit_of_decomposable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.finite_finrank_spinOrbit_of_decomposable

#check MetricReconstruction.coinvariantHomologyIsoTateNegOne

/--
info: 'MetricReconstruction.coinvariantHomologyIsoTateNegOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.coinvariantHomologyIsoTateNegOne

#check MetricReconstruction.nonempty_spinThirdIntegralHomologyIso

/--
info: 'MetricReconstruction.nonempty_spinThirdIntegralHomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nonempty_spinThirdIntegralHomologyIso

#check MetricReconstruction.rips_metric_reconstruction_Ioc
/--
info: 'MetricReconstruction.rips_metric_reconstruction_Ioc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rips_metric_reconstruction_Ioc

#check MetricReconstruction.open_realization_reconstruction_Ioc
/--
info: 'MetricReconstruction.open_realization_reconstruction_Ioc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.open_realization_reconstruction_Ioc

#check MetricReconstruction.open_cover_toThickening
/--
info: 'MetricReconstruction.open_cover_toThickening' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.open_cover_toThickening

#check MetricReconstruction.open_cover_toThickening_weak
/--
info: 'MetricReconstruction.open_cover_toThickening_weak' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.open_cover_toThickening_weak

#check MetricReconstruction.vietoris_homology_cohomology_iso
/--
info: 'MetricReconstruction.vietoris_homology_cohomology_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.vietoris_homology_cohomology_iso

#check MetricReconstruction.mem_ambientCechLtComplex
/--
info: 'MetricReconstruction.mem_ambientCechLtComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.mem_ambientCechLtComplex

#check MetricReconstruction.ambientCechLtComplex_id
/--
info: 'MetricReconstruction.ambientCechLtComplex_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.ambientCechLtComplex_id

#check MetricReconstruction.ambient_cech_toThickening
/--
info: 'MetricReconstruction.ambient_cech_toThickening' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.ambient_cech_toThickening

#check MetricReconstruction.openRipsRealizationPersistentHomologyIso_hom_app
/--
info: 'MetricReconstruction.openRipsRealizationPersistentHomologyIso_hom_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.openRipsRealizationPersistentHomologyIso_hom_app

#check MetricReconstruction.openCechRealizationPersistentHomologyIso_hom_app
/--
info: 'MetricReconstruction.openCechRealizationPersistentHomologyIso_hom_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.openCechRealizationPersistentHomologyIso_hom_app

#check MetricReconstruction.PositiveReach.exists_equiv_of_star
/--
info: 'MetricReconstruction.PositiveReach.exists_equiv_of_star' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PositiveReach.exists_equiv_of_star

#check MetricReconstruction.PositiveReach.mean_mem_tube
/--
info: 'MetricReconstruction.PositiveReach.mean_mem_tube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PositiveReach.mean_mem_tube

#check MetricReconstruction.PositiveReach.retract_dirac
/--
info: 'MetricReconstruction.PositiveReach.retract_dirac' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PositiveReach.retract_dirac

#check MetricReconstruction.PositiveReach.adams_mirth_lemma_3_3_lt
/--
info: 'MetricReconstruction.PositiveReach.adams_mirth_lemma_3_3_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PositiveReach.adams_mirth_lemma_3_3_lt

#check MetricReconstruction.PositiveReach.adams_mirth_theorem_3_4_lt
/--
info: 'MetricReconstruction.PositiveReach.adams_mirth_theorem_3_4_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PositiveReach.adams_mirth_theorem_3_4_lt

#check MetricReconstruction.PositiveReach.adams_mirth_lemma_3_3_le
/--
info: 'MetricReconstruction.PositiveReach.adams_mirth_lemma_3_3_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PositiveReach.adams_mirth_lemma_3_3_le

#check MetricReconstruction.PositiveReach.adams_mirth_theorem_3_4_le
/--
info: 'MetricReconstruction.PositiveReach.adams_mirth_theorem_3_4_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PositiveReach.adams_mirth_theorem_3_4_le

#check MetricReconstruction.PositiveReach.mem_ambientCechLt
/--
info: 'MetricReconstruction.PositiveReach.mem_ambientCechLt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PositiveReach.mem_ambientCechLt

#check MetricReconstruction.PositiveReach.mem_ambientCechLe
/--
info: 'MetricReconstruction.PositiveReach.mem_ambientCechLe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PositiveReach.mem_ambientCechLe

#check MetricReconstruction.PositiveReach.cechWithCenters_lt_eq
/--
info: 'MetricReconstruction.PositiveReach.cechWithCenters_lt_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PositiveReach.cechWithCenters_lt_eq

#check MetricReconstruction.PositiveReach.cechWithCenters_le_eq
/--
info: 'MetricReconstruction.PositiveReach.cechWithCenters_le_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PositiveReach.cechWithCenters_le_eq

#check MetricReconstruction.PositiveReach.cech_mean_projection
/--
info: 'MetricReconstruction.PositiveReach.cech_mean_projection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PositiveReach.cech_mean_projection

#check MetricReconstruction.PositiveReach.cech_deformation
/--
info: 'MetricReconstruction.PositiveReach.cech_deformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PositiveReach.cech_deformation

#check MetricReconstruction.PositiveReach.adams_mirth_theorem_4_5_ambient_lt
/--
info: 'MetricReconstruction.PositiveReach.adams_mirth_theorem_4_5_ambient_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PositiveReach.adams_mirth_theorem_4_5_ambient_lt

#check MetricReconstruction.PositiveReach.adams_mirth_theorem_4_5_ambient_le
/--
info: 'MetricReconstruction.PositiveReach.adams_mirth_theorem_4_5_ambient_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PositiveReach.adams_mirth_theorem_4_5_ambient_le

#check MetricReconstruction.PositiveReach.adams_mirth_theorem_4_5_intrinsic_lt
/--
info: 'MetricReconstruction.PositiveReach.adams_mirth_theorem_4_5_intrinsic_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PositiveReach.adams_mirth_theorem_4_5_intrinsic_lt

#check MetricReconstruction.PositiveReach.adams_mirth_theorem_4_5_intrinsic_le
/--
info: 'MetricReconstruction.PositiveReach.adams_mirth_theorem_4_5_intrinsic_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.PositiveReach.adams_mirth_theorem_4_5_intrinsic_le

/-! Algebraic stability for persistence modules indexed by the real numbers. -/

#check @MetricReconstruction.IsRealQTame

/--
info: 'MetricReconstruction.IsRealQTame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.IsRealQTame

#check @MetricReconstruction.IsIntervalDiagram

/--
info: 'MetricReconstruction.IsIntervalDiagram' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.IsIntervalDiagram

#check @MetricReconstruction.HasIntervalMatching

/--
info: 'MetricReconstruction.HasIntervalMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.HasIntervalMatching

#check @MetricReconstruction.intervalBottleneckDistance

/--
info: 'MetricReconstruction.intervalBottleneckDistance' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.intervalBottleneckDistance

#check @MetricReconstruction.exists_persistenceDiagramLabel_equiv_of_rank_eq

/--
info: 'MetricReconstruction.exists_persistenceDiagramLabel_equiv_of_rank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_persistenceDiagramLabel_equiv_of_rank_eq

#check @MetricReconstruction.persistenceRank_eq_ncard_decoratedLabels

/--
info: 'MetricReconstruction.persistenceRank_eq_ncard_decoratedLabels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceRank_eq_ncard_decoratedLabels

#check @MetricReconstruction.hasIntervalMatching_of_interleaving

/--
info: 'MetricReconstruction.hasIntervalMatching_of_interleaving' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.hasIntervalMatching_of_interleaving

#check @MetricReconstruction.intervalBottleneckDistance_le_interleavingDist

/--
info: 'MetricReconstruction.intervalBottleneckDistance_le_interleavingDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.intervalBottleneckDistance_le_interleavingDist

#check @MetricReconstruction.IsRealQTame.exists_isIntervalDiagram

/--
info: 'MetricReconstruction.IsRealQTame.exists_isIntervalDiagram' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.IsRealQTame.exists_isIntervalDiagram

#check @MetricReconstruction.IsIntervalDiagram.hasIntervalMatching_zero

/--
info: 'MetricReconstruction.IsIntervalDiagram.hasIntervalMatching_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.IsIntervalDiagram.hasIntervalMatching_zero

#check MetricReconstruction.persistenceBottleneckDistance_restrictScale_le
/-- info: 'MetricReconstruction.persistenceBottleneckDistance_restrictScale_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.persistenceBottleneckDistance_restrictScale_le

#check MetricReconstruction.isQTameReal_of_forall_interleaving
/-- info: 'MetricReconstruction.isQTameReal_of_forall_interleaving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isQTameReal_of_forall_interleaving

#check MetricReconstruction.isQTameReal_dowker
/-- info: 'MetricReconstruction.isQTameReal_dowker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isQTameReal_dowker

#check MetricReconstruction.isQTameReal_dowker_swap
/-- info: 'MetricReconstruction.isQTameReal_dowker_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isQTameReal_dowker_swap

#check MetricReconstruction.dowker_bottleneckDistance_le
/-- info: 'MetricReconstruction.dowker_bottleneckDistance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.dowker_bottleneckDistance_le

#check MetricReconstruction.isQTameReal_ambientCech
/-- info: 'MetricReconstruction.isQTameReal_ambientCech' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isQTameReal_ambientCech

#check MetricReconstruction.ambientCech_bottleneckDistance_le
/-- info: 'MetricReconstruction.ambientCech_bottleneckDistance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.ambientCech_bottleneckDistance_le

#check MetricReconstruction.witness_bottleneckDistance_le
/-- info: 'MetricReconstruction.witness_bottleneckDistance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.witness_bottleneckDistance_le

#check MetricReconstruction.isQTameReal_functionRips
/-- info: 'MetricReconstruction.isQTameReal_functionRips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isQTameReal_functionRips

#check MetricReconstruction.functionRips_bottleneckDistance_le
/-- info: 'MetricReconstruction.functionRips_bottleneckDistance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.functionRips_bottleneckDistance_le

#check MetricReconstruction.isQTame_vietorisRipsLe_realization
/-- info: 'MetricReconstruction.isQTame_vietorisRipsLe_realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.isQTame_vietorisRipsLe_realization

#check MetricReconstruction.rank_homology_vietorisRipsLt_le_aleph0
/-- info: 'MetricReconstruction.rank_homology_vietorisRipsLt_le_aleph0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rank_homology_vietorisRipsLt_le_aleph0

#check MetricReconstruction.sublevelInterleaving
/-- info: 'MetricReconstruction.sublevelInterleaving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.sublevelInterleaving

#check MetricReconstruction.sublevel_bottleneckDistance_le
/-- info: 'MetricReconstruction.sublevel_bottleneckDistance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.sublevel_bottleneckDistance_le

#check MetricReconstruction.sublevel_bottleneckDistance_le_norm
/-- info: 'MetricReconstruction.sublevel_bottleneckDistance_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.sublevel_bottleneckDistance_le_norm

#check MetricReconstruction.infDist_bottleneckDistance_le
/-- info: 'MetricReconstruction.infDist_bottleneckDistance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.infDist_bottleneckDistance_le

#check MetricReconstruction.rank_eq_of_interleaving
/-- info: 'MetricReconstruction.rank_eq_of_interleaving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.rank_eq_of_interleaving

#check MetricReconstruction.homology_inference
/-- info: 'MetricReconstruction.homology_inference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.homology_inference

#check MetricReconstruction.nonempty_homotopyEquiv_realization_vietorisRipsLt
/-- info: 'MetricReconstruction.nonempty_homotopyEquiv_realization_vietorisRipsLt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.nonempty_homotopyEquiv_realization_vietorisRipsLt

#check MetricReconstruction.exists_realization_vietorisRipsLt_scale
/-- info: 'MetricReconstruction.exists_realization_vietorisRipsLt_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_realization_vietorisRipsLt_scale
