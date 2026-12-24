import TopComb.Index.EquivHopf.Additivity
import TopComb.Index.EquivHopf.BundleChart
import TopComb.Index.EquivHopf.BundleRetraction
import TopComb.Index.EquivHopf.BundleThom
import TopComb.Index.EquivHopf.CapNormalization
import TopComb.Index.EquivHopf.CircleDegree
import TopComb.Index.EquivHopf.ConeExtension
import TopComb.Index.EquivHopf.ConeIndex
import TopComb.Index.EquivHopf.CupOrientation
import TopComb.Index.EquivHopf.CylinderDegree
import TopComb.Index.EquivHopf.IndexModel
import TopComb.Index.EquivHopf.IntBundleThom
import TopComb.Index.EquivHopf.LineIndex
import TopComb.Index.EquivHopf.LocalProduct
import TopComb.Index.EquivHopf.ManifoldApprox
import TopComb.Index.EquivHopf.ManifoldAvoid
import TopComb.Index.EquivHopf.ManifoldBall
import TopComb.Index.EquivHopf.ManifoldComparison
import TopComb.Index.EquivHopf.ManifoldCutoff
import TopComb.Index.EquivHopf.ManifoldEmbedding
import TopComb.Index.EquivHopf.ManifoldExtension
import TopComb.Index.EquivHopf.ManifoldFamily
import TopComb.Index.EquivHopf.ManifoldLocalDegree
import TopComb.Index.EquivHopf.ManifoldOpen
import TopComb.Index.EquivHopf.ManifoldOrientation
import TopComb.Index.EquivHopf.ManifoldPerturb
import TopComb.Index.EquivHopf.ManifoldRetraction
import TopComb.Index.EquivHopf.ManifoldTransverse
import TopComb.Index.EquivHopf.NormalChart
import TopComb.Index.EquivHopf.NormalCone
import TopComb.Index.EquivHopf.NormalSupport
import TopComb.Index.EquivHopf.OrbitIndex
import TopComb.Index.EquivHopf.OrbitPieces
import TopComb.Index.EquivHopf.OrderedProduct
import TopComb.Index.EquivHopf.OrientationGlue
import TopComb.Index.EquivHopf.ProductCap
import TopComb.Index.EquivHopf.ProductCapSupport
import TopComb.Index.EquivHopf.ProductIndex
import TopComb.Index.EquivHopf.Products
import TopComb.Index.EquivHopf.RadialAction
import TopComb.Index.EquivHopf.Relative
import TopComb.Index.EquivHopf.RetractCap
import TopComb.Index.EquivHopf.ScaleIndex
import TopComb.Index.EquivHopf.SphereJoin
import TopComb.Index.EquivHopf.SupportedCap
import TopComb.Index.EquivHopf.TriadCap
import TopComb.Index.EquivHopf.TriadPairing
import TopComb.Index.EquivHopf.TubeClass

/-! # Degree results for Kushkuley and Balanov. Statements and transitive axioms -/

-- TopComb.Index.EquivHopf.Additivity

#check TopComb.EquivHopf.pieceClass

#check TopComb.EquivHopf.restriction_pieceClass_mem
/-- info: 'TopComb.EquivHopf.restriction_pieceClass_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.restriction_pieceClass_mem

#check TopComb.EquivHopf.restriction_pieceClass_notMem
/-- info: 'TopComb.EquivHopf.restriction_pieceClass_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.restriction_pieceClass_notMem

#check TopComb.EquivHopf.sum_pieceClass
/-- info: 'TopComb.EquivHopf.sum_pieceClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.sum_pieceClass

#check TopComb.EquivHopf.isCompact_piece
/-- info: 'TopComb.EquivHopf.isCompact_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.isCompact_piece

#check TopComb.EquivHopf.localDegree_eq_sum_open
/-- info: 'TopComb.EquivHopf.localDegree_eq_sum_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.localDegree_eq_sum_open

-- TopComb.Index.EquivHopf.BundleChart

#check TopComb.EquivHopf.isOpenEmbedding_bundleChart
/-- info: 'TopComb.EquivHopf.isOpenEmbedding_bundleChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.isOpenEmbedding_bundleChart

#check TopComb.EquivHopf.bundleChart

#check TopComb.EquivHopf.bundleChart_zero
/-- info: 'TopComb.EquivHopf.bundleChart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.bundleChart_zero

#check TopComb.EquivHopf.bundleChart_proj
/-- info: 'TopComb.EquivHopf.bundleChart_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.bundleChart_proj

-- TopComb.Index.EquivHopf.BundleRetraction

#check TopComb.EquivHopf.bundleProjection

#check TopComb.EquivHopf.bundleZeroSection

#check TopComb.EquivHopf.bundleProjection_leftInverse
/-- info: 'TopComb.EquivHopf.bundleProjection_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.bundleProjection_leftInverse

#check TopComb.EquivHopf.bundleContraction

#check TopComb.EquivHopf.bundleProjection_contraction
/-- info: 'TopComb.EquivHopf.bundleProjection_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.bundleProjection_contraction

#check TopComb.EquivHopf.bundleContraction_zeroSection
/-- info: 'TopComb.EquivHopf.bundleContraction_zeroSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.bundleContraction_zeroSection

-- TopComb.Index.EquivHopf.BundleThom

#check TopComb.EquivHopf.bundleThomPairMap

#check TopComb.EquivHopf.bundleThom

#check TopComb.EquivHopf.bundleThom_restrict
/-- info: 'TopComb.EquivHopf.bundleThom_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.bundleThom_restrict

-- TopComb.Index.EquivHopf.CapNormalization

#check TopComb.EquivHopf.eq_orientation_of_kronecker_one
/-- info: 'TopComb.EquivHopf.eq_orientation_of_kronecker_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.eq_orientation_of_kronecker_one

#check TopComb.EquivHopf.pointCapProj_orientation
/-- info: 'TopComb.EquivHopf.pointCapProj_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.pointCapProj_orientation

-- TopComb.Index.EquivHopf.CircleDegree

#check TopComb.EquivHopf.degree_circle_eq_circleDegree
/-- info: 'TopComb.EquivHopf.degree_circle_eq_circleDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.degree_circle_eq_circleDegree

#check TopComb.EquivHopf.degree_circle_zpow
/-- info: 'TopComb.EquivHopf.degree_circle_zpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.degree_circle_zpow

#check TopComb.EquivHopf.degree_circle_pow
/-- info: 'TopComb.EquivHopf.degree_circle_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.degree_circle_pow

-- TopComb.Index.EquivHopf.ConeExtension

#check TopComb.EquivHopf.exists_equivariant_cone_extension_compact
/-- info: 'TopComb.EquivHopf.exists_equivariant_cone_extension_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_equivariant_cone_extension_compact

#check TopComb.EquivHopf.exists_equivariant_cone_extension
/-- info: 'TopComb.EquivHopf.exists_equivariant_cone_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_equivariant_cone_extension

-- TopComb.Index.EquivHopf.ConeIndex

#check TopComb.EquivHopf.sphereBoundaryOrientation

#check TopComb.EquivHopf.fundamentalClass_sphereBoundaryOrientation
/-- info: 'TopComb.EquivHopf.fundamentalClass_sphereBoundaryOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.fundamentalClass_sphereBoundaryOrientation

#check TopComb.EquivHopf.map_sphereClass_normalCone
/-- info: 'TopComb.EquivHopf.map_sphereClass_normalCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.map_sphereClass_normalCone

#check TopComb.EquivHopf.localIndex_normalCone
/-- info: 'TopComb.EquivHopf.localIndex_normalCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.localIndex_normalCone

-- TopComb.Index.EquivHopf.CupOrientation

#check TopComb.EquivHopf.CupOriented

#check TopComb.EquivHopf.pointMap_comap_val
/-- info: 'TopComb.EquivHopf.pointMap_comap_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.pointMap_comap_val

#check TopComb.EquivHopf.kronecker_comap_point
/-- info: 'TopComb.EquivHopf.kronecker_comap_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.kronecker_comap_point

#check TopComb.EquivHopf.dual_eq_restrict
/-- info: 'TopComb.EquivHopf.dual_eq_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.dual_eq_restrict

#check TopComb.EquivHopf.CupOriented.comap
/-- info: 'TopComb.EquivHopf.CupOriented.comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.CupOriented.comap

#check TopComb.EquivHopf.homologyπ_orientation
/-- info: 'TopComb.EquivHopf.homologyπ_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.homologyπ_orientation

#check TopComb.EquivHopf.cupOriented_prodOrientation
/-- info: 'TopComb.EquivHopf.cupOriented_prodOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.cupOriented_prodOrientation

#check TopComb.EquivHopf.exists_oriented_compactification
/-- info: 'TopComb.EquivHopf.exists_oriented_compactification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_oriented_compactification

#check TopComb.EquivHopf.exists_orientation_extending
/-- info: 'TopComb.EquivHopf.exists_orientation_extending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_orientation_extending

#check TopComb.EquivHopf.exists_cupOriented_of_embeddings
/-- info: 'TopComb.EquivHopf.exists_cupOriented_of_embeddings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_cupOriented_of_embeddings

#check TopComb.EquivHopf.exists_cupOriented_linear
/-- info: 'TopComb.EquivHopf.exists_cupOriented_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_cupOriented_linear

#check TopComb.EquivHopf.cupOriented_of_comap
/-- info: 'TopComb.EquivHopf.cupOriented_of_comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.cupOriented_of_comap

-- TopComb.Index.EquivHopf.CylinderDegree

#check TopComb.EquivHopf.degree_self_eq
/-- info: 'TopComb.EquivHopf.degree_self_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.degree_self_eq

#check TopComb.EquivHopf.degree_self_of_openEmbedding
/-- info: 'TopComb.EquivHopf.degree_self_of_openEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.degree_self_of_openEmbedding

#check TopComb.EquivHopf.degree_prodMap_id_ioo
/-- info: 'TopComb.EquivHopf.degree_prodMap_id_ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.degree_prodMap_id_ioo

-- TopComb.Index.EquivHopf.IndexModel

#check TopComb.EquivHopf.changeOrientationModel

#check TopComb.EquivHopf.changeOrientationModel_apply
/-- info: 'TopComb.EquivHopf.changeOrientationModel_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.changeOrientationModel_apply

#check TopComb.EquivHopf.localIndex_changeOrientationModel
/-- info: 'TopComb.EquivHopf.localIndex_changeOrientationModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.localIndex_changeOrientationModel

-- TopComb.Index.EquivHopf.IntBundleThom

#check TopComb.EquivHopf.intBundleThom

#check TopComb.EquivHopf.intBundleThom_restrict
/-- info: 'TopComb.EquivHopf.intBundleThom_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.intBundleThom_restrict

-- TopComb.Index.EquivHopf.LineIndex

#check TopComb.EquivHopf.normalCone_eq_linearIsometry_of_nonconstant
/-- info: 'TopComb.EquivHopf.normalCone_eq_linearIsometry_of_nonconstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.normalCone_eq_linearIsometry_of_nonconstant

#check TopComb.EquivHopf.isProperMap_normalCone
/-- info: 'TopComb.EquivHopf.isProperMap_normalCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.isProperMap_normalCone

#check TopComb.EquivHopf.localIndex_normalCone_eq_degree
/-- info: 'TopComb.EquivHopf.localIndex_normalCone_eq_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.localIndex_normalCone_eq_degree

#check TopComb.EquivHopf.localIndex_normalCone_of_not_surjective
/-- info: 'TopComb.EquivHopf.localIndex_normalCone_of_not_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.localIndex_normalCone_of_not_surjective

#check TopComb.EquivHopf.localIndex_normalCone_eq_one_iff
/-- info: 'TopComb.EquivHopf.localIndex_normalCone_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.localIndex_normalCone_eq_one_iff

#check TopComb.EquivHopf.localIndex_normalCone_of_nonconstant
/-- info: 'TopComb.EquivHopf.localIndex_normalCone_of_nonconstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.localIndex_normalCone_of_nonconstant

#check TopComb.EquivHopf.localIndex_normalCone_eq_zero_iff
/-- info: 'TopComb.EquivHopf.localIndex_normalCone_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.localIndex_normalCone_eq_zero_iff

-- TopComb.Index.EquivHopf.LocalProduct

#check TopComb.EquivHopf.intMul

#check TopComb.EquivHopf.intCup_eval_intCross
/-- info: 'TopComb.EquivHopf.intCup_eval_intCross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.intCup_eval_intCross

#check TopComb.EquivHopf.exists_intCup_eval_one
/-- info: 'TopComb.EquivHopf.exists_intCup_eval_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_intCup_eval_one

#check TopComb.EquivHopf.pointPair

#check TopComb.EquivHopf.PointClass

#check TopComb.EquivHopf.point_compl_subset
/-- info: 'TopComb.EquivHopf.point_compl_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.point_compl_subset

#check TopComb.EquivHopf.pointCup

#check TopComb.EquivHopf.pointCup_eval_intCross
/-- info: 'TopComb.EquivHopf.pointCup_eval_intCross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.pointCup_eval_intCross

#check TopComb.EquivHopf.exists_pointCup_eval_one
/-- info: 'TopComb.EquivHopf.exists_pointCup_eval_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_pointCup_eval_one

#check TopComb.EquivHopf.pointMap

#check TopComb.EquivHopf.pointCup_restrict
/-- info: 'TopComb.EquivHopf.pointCup_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.pointCup_restrict

#check TopComb.EquivHopf.exists_eval_pointMap
/-- info: 'TopComb.EquivHopf.exists_eval_pointMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_eval_pointMap

#check TopComb.EquivHopf.exists_chart_eval_one
/-- info: 'TopComb.EquivHopf.exists_chart_eval_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_chart_eval_one

#check TopComb.EquivHopf.exists_pointCup_eval_one_zero
/-- info: 'TopComb.EquivHopf.exists_pointCup_eval_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_pointCup_eval_one_zero

-- TopComb.Index.EquivHopf.ManifoldApprox

#check TopComb.EquivHopf.equivariantAverage

#check TopComb.EquivHopf.equivariantAverage_apply
/-- info: 'TopComb.EquivHopf.equivariantAverage_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.equivariantAverage_apply

#check TopComb.EquivHopf.norm_equivariantAverage_sub_lt
/-- info: 'TopComb.EquivHopf.norm_equivariantAverage_sub_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.norm_equivariantAverage_sub_lt

#check TopComb.EquivHopf.exists_contMDiff_equivariant_approx
/-- info: 'TopComb.EquivHopf.exists_contMDiff_equivariant_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_contMDiff_equivariant_approx

#check TopComb.EquivHopf.finite_regular_zeros_on
/-- info: 'TopComb.EquivHopf.finite_regular_zeros_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.finite_regular_zeros_on

-- TopComb.Index.EquivHopf.ManifoldAvoid

#check TopComb.EquivHopf.exists_equivariant_ball_extension_avoid
/-- info: 'TopComb.EquivHopf.exists_equivariant_ball_extension_avoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_equivariant_ball_extension_avoid

-- TopComb.Index.EquivHopf.ManifoldBall

#check TopComb.EquivHopf.exists_equivariant_vector_extension
/-- info: 'TopComb.EquivHopf.exists_equivariant_vector_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_equivariant_vector_extension

#check TopComb.EquivHopf.exists_equivariant_ball_extension_regular
/-- info: 'TopComb.EquivHopf.exists_equivariant_ball_extension_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_equivariant_ball_extension_regular

#check TopComb.EquivHopf.exists_equivariant_ball_extension_finite
/-- info: 'TopComb.EquivHopf.exists_equivariant_ball_extension_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_equivariant_ball_extension_finite

#check TopComb.EquivHopf.exists_equivariant_sphere_extension_of_finrank_lt
/-- info: 'TopComb.EquivHopf.exists_equivariant_sphere_extension_of_finrank_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_equivariant_sphere_extension_of_finrank_lt

-- TopComb.Index.EquivHopf.ManifoldComparison

#check TopComb.EquivHopf.cylinderAction

#check TopComb.EquivHopf.exists_free_cylinder_sublevel
/-- info: 'TopComb.EquivHopf.exists_free_cylinder_sublevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_free_cylinder_sublevel

#check TopComb.EquivHopf.card_dvd_degree_sub_of_free_zeros
/-- info: 'TopComb.EquivHopf.card_dvd_degree_sub_of_free_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.card_dvd_degree_sub_of_free_zeros

#check TopComb.EquivHopf.card_dvd_degree_sub_manifold
/-- info: 'TopComb.EquivHopf.card_dvd_degree_sub_manifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.card_dvd_degree_sub_manifold

-- TopComb.Index.EquivHopf.ManifoldCutoff

#check TopComb.EquivHopf.exists_equivariant_finite_cylinder_zeros
/-- info: 'TopComb.EquivHopf.exists_equivariant_finite_cylinder_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_equivariant_finite_cylinder_zeros

-- TopComb.Index.EquivHopf.ManifoldEmbedding

#check TopComb.EquivHopf.OrbitSum

#check TopComb.EquivHopf.shiftRepresentation

#check TopComb.EquivHopf.norm_shiftRepresentation
/-- info: 'TopComb.EquivHopf.norm_shiftRepresentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.norm_shiftRepresentation

#check TopComb.EquivHopf.orbitLift

#check TopComb.EquivHopf.orbitLift_equivariant
/-- info: 'TopComb.EquivHopf.orbitLift_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.orbitLift_equivariant

#check TopComb.EquivHopf.isSmoothEmbedding_orbitLift
/-- info: 'TopComb.EquivHopf.isSmoothEmbedding_orbitLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.isSmoothEmbedding_orbitLift

#check TopComb.EquivHopf.exists_equivariant_smooth_embedding
/-- info: 'TopComb.EquivHopf.exists_equivariant_smooth_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_equivariant_smooth_embedding

#check TopComb.EquivHopf.exists_equivariant_smooth_embedding_two_mul_add_one
/-- info: 'TopComb.EquivHopf.exists_equivariant_smooth_embedding_two_mul_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_equivariant_smooth_embedding_two_mul_add_one

-- TopComb.Index.EquivHopf.ManifoldExtension

#check TopComb.EquivHopf.exists_equivariant_cylinder_extension
/-- info: 'TopComb.EquivHopf.exists_equivariant_cylinder_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_equivariant_cylinder_extension

-- TopComb.Index.EquivHopf.ManifoldFamily

#check TopComb.EquivHopf.exists_equivariant_linear_shift
/-- info: 'TopComb.EquivHopf.exists_equivariant_linear_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_equivariant_linear_shift

#check TopComb.EquivHopf.exists_equivariant_manifold_shift_supported
/-- info: 'TopComb.EquivHopf.exists_equivariant_manifold_shift_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_equivariant_manifold_shift_supported

#check TopComb.EquivHopf.exists_equivariant_submersion_family_supported
/-- info: 'TopComb.EquivHopf.exists_equivariant_submersion_family_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_equivariant_submersion_family_supported

#check TopComb.EquivHopf.exists_equivariant_submersion_family
/-- info: 'TopComb.EquivHopf.exists_equivariant_submersion_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_equivariant_submersion_family

-- TopComb.Index.EquivHopf.ManifoldLocalDegree

#check TopComb.EquivHopf.exists_equivariant_finite_zeros
/-- info: 'TopComb.EquivHopf.exists_equivariant_finite_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_equivariant_finite_zeros

#check TopComb.EquivHopf.card_dvd_localDegree_of_free_sublevel
/-- info: 'TopComb.EquivHopf.card_dvd_localDegree_of_free_sublevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.card_dvd_localDegree_of_free_sublevel

-- TopComb.Index.EquivHopf.ManifoldOpen

#check TopComb.EquivHopf.regularPoint_slice_iff
/-- info: 'TopComb.EquivHopf.regularPoint_slice_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.regularPoint_slice_iff

#check TopComb.EquivHopf.isOpen_regular_slices
/-- info: 'TopComb.EquivHopf.isOpen_regular_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.isOpen_regular_slices

#check TopComb.EquivHopf.regularPoint_uncurry_iff
/-- info: 'TopComb.EquivHopf.regularPoint_uncurry_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.regularPoint_uncurry_iff

#check TopComb.EquivHopf.isOpen_manifold_regular
/-- info: 'TopComb.EquivHopf.isOpen_manifold_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.isOpen_manifold_regular

-- TopComb.Index.EquivHopf.ManifoldOrientation

#check TopComb.EquivHopf.isFundamentalClass_sphereClass
/-- info: 'TopComb.EquivHopf.isFundamentalClass_sphereClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.isFundamentalClass_sphereClass

#check TopComb.EquivHopf.nonempty_cylinder_orientation
/-- info: 'TopComb.EquivHopf.nonempty_cylinder_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.nonempty_cylinder_orientation

-- TopComb.Index.EquivHopf.ManifoldPerturb

#check TopComb.EquivHopf.exists_equivariant_manifold_shift
/-- info: 'TopComb.EquivHopf.exists_equivariant_manifold_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_equivariant_manifold_shift

#check TopComb.EquivHopf.exists_manifold_regular_approx
/-- info: 'TopComb.EquivHopf.exists_manifold_regular_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_manifold_regular_approx

-- TopComb.Index.EquivHopf.ManifoldRetraction

#check TopComb.EquivHopf.sub_mem_normalSubspace_of_nearest
/-- info: 'TopComb.EquivHopf.sub_mem_normalSubspace_of_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.sub_mem_normalSubspace_of_nearest

#check TopComb.EquivHopf.IsNearestRetraction

#check TopComb.EquivHopf.exists_smooth_nearest_retraction
/-- info: 'TopComb.EquivHopf.exists_smooth_nearest_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_smooth_nearest_retraction

#check TopComb.EquivHopf.exists_equivariant_smooth_nearest_retraction
/-- info: 'TopComb.EquivHopf.exists_equivariant_smooth_nearest_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_equivariant_smooth_nearest_retraction

#check TopComb.EquivHopf.exists_equivariant_smooth_embedding_retraction
/-- info: 'TopComb.EquivHopf.exists_equivariant_smooth_embedding_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_equivariant_smooth_embedding_retraction

#check TopComb.EquivHopf.IsNearestRetraction.mem_iff
/-- info: 'TopComb.EquivHopf.IsNearestRetraction.mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.IsNearestRetraction.mem_iff

#check TopComb.EquivHopf.IsNearestRetraction.tubeHomeomorph

#check TopComb.EquivHopf.IsNearestRetraction.tubeHomeomorph_apply
/-- info: 'TopComb.EquivHopf.IsNearestRetraction.tubeHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.IsNearestRetraction.tubeHomeomorph_apply

#check TopComb.EquivHopf.IsNearestRetraction.tubeHomeomorph_symm_apply
/-- info: 'TopComb.EquivHopf.IsNearestRetraction.tubeHomeomorph_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.IsNearestRetraction.tubeHomeomorph_symm_apply

-- TopComb.Index.EquivHopf.ManifoldTransverse

#check TopComb.EquivHopf.residual_regular_translations
/-- info: 'TopComb.EquivHopf.residual_regular_translations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.residual_regular_translations

#check TopComb.EquivHopf.exists_equivariant_transverse_approx
/-- info: 'TopComb.EquivHopf.exists_equivariant_transverse_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_equivariant_transverse_approx

-- TopComb.Index.EquivHopf.NormalChart

#check TopComb.EquivHopf.normalChartFibre

#check TopComb.EquivHopf.normalChart_restrict_of_fibre
/-- info: 'TopComb.EquivHopf.normalChart_restrict_of_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.normalChart_restrict_of_fibre

-- TopComb.Index.EquivHopf.NormalCone

#check TopComb.EquivHopf.normalCone

#check TopComb.EquivHopf.normalCone_norm
/-- info: 'TopComb.EquivHopf.normalCone_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.normalCone_norm

#check TopComb.EquivHopf.normalCone_eq_zero_iff
/-- info: 'TopComb.EquivHopf.normalCone_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.normalCone_eq_zero_iff

#check TopComb.EquivHopf.normalCone_zero
/-- info: 'TopComb.EquivHopf.normalCone_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.normalCone_zero

#check TopComb.EquivHopf.normalCone_coe
/-- info: 'TopComb.EquivHopf.normalCone_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.normalCone_coe

#check TopComb.EquivHopf.normalCone_smul_coe
/-- info: 'TopComb.EquivHopf.normalCone_smul_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.normalCone_smul_coe

-- TopComb.Index.EquivHopf.NormalSupport

#check TopComb.EquivHopf.isZero_singularCohomology_inner_normalSupport
/-- info: 'TopComb.EquivHopf.isZero_singularCohomology_inner_normalSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.isZero_singularCohomology_inner_normalSupport

#check TopComb.EquivHopf.mono_singularCohomologyMap_normalSupport
/-- info: 'TopComb.EquivHopf.mono_singularCohomologyMap_normalSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.mono_singularCohomologyMap_normalSupport

#check TopComb.EquivHopf.subsingleton_singularCohomology_normalSupport
/-- info: 'TopComb.EquivHopf.subsingleton_singularCohomology_normalSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.subsingleton_singularCohomology_normalSupport

#check TopComb.EquivHopf.singularCohomologyMap_prodThomPairFiberMap_eq
/-- info: 'TopComb.EquivHopf.singularCohomologyMap_prodThomPairFiberMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.singularCohomologyMap_prodThomPairFiberMap_eq

#check TopComb.EquivHopf.singularCohomology_normalSupport_ext
/-- info: 'TopComb.EquivHopf.singularCohomology_normalSupport_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.singularCohomology_normalSupport_ext

#check TopComb.EquivHopf.singularCohomology_normalSupport_eq_zero
/-- info: 'TopComb.EquivHopf.singularCohomology_normalSupport_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.singularCohomology_normalSupport_eq_zero

-- TopComb.Index.EquivHopf.OrbitIndex

#check TopComb.EquivHopf.degree_homeomorph
/-- info: 'TopComb.EquivHopf.degree_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.degree_homeomorph

#check TopComb.EquivHopf.degree_eq_localIndex_homeomorph
/-- info: 'TopComb.EquivHopf.degree_eq_localIndex_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.degree_eq_localIndex_homeomorph

#check TopComb.EquivHopf.orientationCharacter

#check TopComb.EquivHopf.Concordant

#check TopComb.EquivHopf.degree_eq_zero_of_not_concordant
/-- info: 'TopComb.EquivHopf.degree_eq_zero_of_not_concordant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.degree_eq_zero_of_not_concordant

#check TopComb.EquivHopf.localIndex_smul_of_concordant
/-- info: 'TopComb.EquivHopf.localIndex_smul_of_concordant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.localIndex_smul_of_concordant

#check TopComb.EquivHopf.degree_eq_card_orbit_mul
/-- info: 'TopComb.EquivHopf.degree_eq_card_orbit_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.degree_eq_card_orbit_mul

-- TopComb.Index.EquivHopf.OrbitPieces

#check TopComb.EquivHopf.localDegree_translate
/-- info: 'TopComb.EquivHopf.localDegree_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.localDegree_translate

#check TopComb.EquivHopf.localDegree_eq_sum_card_mul
/-- info: 'TopComb.EquivHopf.localDegree_eq_sum_card_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.localDegree_eq_sum_card_mul

-- TopComb.Index.EquivHopf.OrderedProduct

#check TopComb.EquivHopf.exists_full_chart
/-- info: 'TopComb.EquivHopf.exists_full_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_full_chart

#check TopComb.EquivHopf.CupOriented.unique
/-- info: 'TopComb.EquivHopf.CupOriented.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.CupOriented.unique

#check TopComb.EquivHopf.exists_cupOriented_chart
/-- info: 'TopComb.EquivHopf.exists_cupOriented_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_cupOriented_chart

#check TopComb.EquivHopf.exists_cupOriented_near
/-- info: 'TopComb.EquivHopf.exists_cupOriented_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_cupOriented_near

#check TopComb.EquivHopf.existsUnique_cupOriented
/-- info: 'TopComb.EquivHopf.existsUnique_cupOriented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.existsUnique_cupOriented

-- TopComb.Index.EquivHopf.OrientationGlue

#check TopComb.EquivHopf.localOrientationTransport_openEmbedding
/-- info: 'TopComb.EquivHopf.localOrientationTransport_openEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.localOrientationTransport_openEmbedding

#check TopComb.EquivHopf.exists_orientation_of_local_transport
/-- info: 'TopComb.EquivHopf.exists_orientation_of_local_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_orientation_of_local_transport

#check TopComb.EquivHopf.localOrientationTransport_of_range
/-- info: 'TopComb.EquivHopf.localOrientationTransport_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.localOrientationTransport_of_range

#check TopComb.EquivHopf.exists_orientation_of_local
/-- info: 'TopComb.EquivHopf.exists_orientation_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.exists_orientation_of_local

-- TopComb.Index.EquivHopf.ProductCap

#check TopComb.EquivHopf.productCapExcisive
/-- info: 'TopComb.EquivHopf.productCapExcisive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.productCapExcisive

#check TopComb.EquivHopf.pointCapProj

-- TopComb.Index.EquivHopf.ProductCapSupport

#check TopComb.EquivHopf.productBasePair

#check TopComb.EquivHopf.productBaseProjection

#check TopComb.EquivHopf.productZeroSection

#check TopComb.EquivHopf.productBaseProjectionHomotopy

#check TopComb.EquivHopf.productBaseProjectionIso

#check TopComb.EquivHopf.productCap_compl_subset
/-- info: 'TopComb.EquivHopf.productCap_compl_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.productCap_compl_subset

#check TopComb.EquivHopf.productCap

#check TopComb.EquivHopf.triadCap_restrict
/-- info: 'TopComb.EquivHopf.triadCap_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.triadCap_restrict

#check TopComb.EquivHopf.productCap_restrict
/-- info: 'TopComb.EquivHopf.productCap_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.productCap_restrict

-- TopComb.Index.EquivHopf.ProductIndex

#check TopComb.EquivHopf.pointFibreMap

#check TopComb.EquivHopf.prodMap_point_fibre
/-- info: 'TopComb.EquivHopf.prodMap_point_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.prodMap_point_fibre

#check TopComb.EquivHopf.pointCup_naturality
/-- info: 'TopComb.EquivHopf.pointCup_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.pointCup_naturality

#check TopComb.EquivHopf.pointCup_zsmul
/-- info: 'TopComb.EquivHopf.pointCup_zsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.pointCup_zsmul

#check TopComb.EquivHopf.pointFibreMap_localIndex
/-- info: 'TopComb.EquivHopf.pointFibreMap_localIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.pointFibreMap_localIndex

#check TopComb.EquivHopf.pointFibreMap_kronecker
/-- info: 'TopComb.EquivHopf.pointFibreMap_kronecker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.pointFibreMap_kronecker

#check TopComb.EquivHopf.pointFibreMap_dual
/-- info: 'TopComb.EquivHopf.pointFibreMap_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.pointFibreMap_dual

#check TopComb.EquivHopf.localIndex_prodMap_of_singleton
/-- info: 'TopComb.EquivHopf.localIndex_prodMap_of_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.localIndex_prodMap_of_singleton

#check TopComb.EquivHopf.localIndex_prodMap
/-- info: 'TopComb.EquivHopf.localIndex_prodMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.localIndex_prodMap

-- TopComb.Index.EquivHopf.Products

#check TopComb.EquivHopf.intCoeff

#check TopComb.EquivHopf.intHomology

#check TopComb.EquivHopf.orientationOfFundamentalClass

#check TopComb.EquivHopf.tensorInt

#check TopComb.EquivHopf.crossChange

#check TopComb.EquivHopf.intCross

#check TopComb.EquivHopf.intCross_smul
/-- info: 'TopComb.EquivHopf.intCross_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.intCross_smul

#check TopComb.EquivHopf.intCross_natural
/-- info: 'TopComb.EquivHopf.intCross_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.intCross_natural

#check TopComb.EquivHopf.isFundamentalClass_intCross
/-- info: 'TopComb.EquivHopf.isFundamentalClass_intCross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.isFundamentalClass_intCross

#check TopComb.EquivHopf.prodOrientation

#check TopComb.EquivHopf.fundamentalClass_prodOrientation
/-- info: 'TopComb.EquivHopf.fundamentalClass_prodOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.fundamentalClass_prodOrientation

#check TopComb.EquivHopf.degree_prodMap
/-- info: 'TopComb.EquivHopf.degree_prodMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.degree_prodMap

-- TopComb.Index.EquivHopf.RadialAction

#check TopComb.EquivHopf.coneMap_leftInverse
/-- info: 'TopComb.EquivHopf.coneMap_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.coneMap_leftInverse

#check TopComb.EquivHopf.radialHomeomorph

#check TopComb.EquivHopf.radialHomeomorph_zero
/-- info: 'TopComb.EquivHopf.radialHomeomorph_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.radialHomeomorph_zero

#check TopComb.EquivHopf.radialHomeomorph_smul
/-- info: 'TopComb.EquivHopf.radialHomeomorph_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.radialHomeomorph_smul

-- TopComb.Index.EquivHopf.Relative

#check TopComb.EquivHopf.relClass

#check TopComb.EquivHopf.existsUnique_eq_zsmul_relClass
/-- info: 'TopComb.EquivHopf.existsUnique_eq_zsmul_relClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.existsUnique_eq_zsmul_relClass

#check TopComb.EquivHopf.relativeDegree

#check TopComb.EquivHopf.relativeDegree_eq_iff
/-- info: 'TopComb.EquivHopf.relativeDegree_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.relativeDegree_eq_iff

#check TopComb.EquivHopf.onBoundary

#check TopComb.EquivHopf.inducedBoundaryClass

#check TopComb.EquivHopf.isFundamentalClass_inducedBoundaryClass
/-- info: 'TopComb.EquivHopf.isFundamentalClass_inducedBoundaryClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.isFundamentalClass_inducedBoundaryClass

#check TopComb.EquivHopf.map_inducedBoundaryClass
/-- info: 'TopComb.EquivHopf.map_inducedBoundaryClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.map_inducedBoundaryClass

#check TopComb.EquivHopf.localDegree_eq_of_mapFundamentalClass
/-- info: 'TopComb.EquivHopf.localDegree_eq_of_mapFundamentalClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.localDegree_eq_of_mapFundamentalClass

#check TopComb.EquivHopf.degree_onBoundary
/-- info: 'TopComb.EquivHopf.degree_onBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.degree_onBoundary

-- TopComb.Index.EquivHopf.RetractCap

#check TopComb.EquivHopf.retractBasePair

#check TopComb.EquivHopf.retractProjection

#check TopComb.EquivHopf.retractSection

#check TopComb.EquivHopf.retractCap_compl_subset
/-- info: 'TopComb.EquivHopf.retractCap_compl_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.retractCap_compl_subset

#check TopComb.EquivHopf.retractCap_point_compl_subset
/-- info: 'TopComb.EquivHopf.retractCap_point_compl_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.retractCap_point_compl_subset

#check TopComb.EquivHopf.retractCapExcisive
/-- info: 'TopComb.EquivHopf.retractCapExcisive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.retractCapExcisive

#check TopComb.EquivHopf.retractCap

#check TopComb.EquivHopf.retractPointCapProj

#check TopComb.EquivHopf.retractProjectionHomotopy

#check TopComb.EquivHopf.retractProjectionIso

#check TopComb.EquivHopf.project_capOnSupport_restrict
/-- info: 'TopComb.EquivHopf.project_capOnSupport_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.project_capOnSupport_restrict

#check TopComb.EquivHopf.project_retractCap_restrict
/-- info: 'TopComb.EquivHopf.project_retractCap_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.project_retractCap_restrict

#check TopComb.EquivHopf.project_retractCap_point
/-- info: 'TopComb.EquivHopf.project_retractCap_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.project_retractCap_point

-- TopComb.Index.EquivHopf.ScaleIndex

#check TopComb.EquivHopf.localIndex_eq_of_homotopy_fibre
/-- info: 'TopComb.EquivHopf.localIndex_eq_of_homotopy_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.localIndex_eq_of_homotopy_fibre

#check TopComb.EquivHopf.localIndex_eq_of_eventually_pos_smul
/-- info: 'TopComb.EquivHopf.localIndex_eq_of_eventually_pos_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.localIndex_eq_of_eventually_pos_smul

#check TopComb.EquivHopf.localIndex_smul_of_pos
/-- info: 'TopComb.EquivHopf.localIndex_smul_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.localIndex_smul_of_pos

-- TopComb.Index.EquivHopf.SphereJoin

#check TopComb.EquivHopf.joinedParameters

#check TopComb.EquivHopf.factors_joinedParameters
/-- info: 'TopComb.EquivHopf.factors_joinedParameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.factors_joinedParameters

#check TopComb.EquivHopf.joinProjection

#check TopComb.EquivHopf.isQuotientMap_joinProjection
/-- info: 'TopComb.EquivHopf.isQuotientMap_joinProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.isQuotientMap_joinProjection

#check TopComb.EquivHopf.sphereJoinMap

#check TopComb.EquivHopf.sphereJoinMap_apply
/-- info: 'TopComb.EquivHopf.sphereJoinMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.sphereJoinMap_apply

#check TopComb.EquivHopf.joinInterior

#check TopComb.EquivHopf.isOpenEmbedding_joinInterior
/-- info: 'TopComb.EquivHopf.isOpenEmbedding_joinInterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.isOpenEmbedding_joinInterior

#check TopComb.EquivHopf.joinInterior_preimage_subset
/-- info: 'TopComb.EquivHopf.joinInterior_preimage_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.joinInterior_preimage_subset

#check TopComb.EquivHopf.degree_sphereJoinMap
/-- info: 'TopComb.EquivHopf.degree_sphereJoinMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.degree_sphereJoinMap

#check TopComb.EquivHopf.joinRepresentation

#check TopComb.EquivHopf.norm_joinRepresentation
/-- info: 'TopComb.EquivHopf.norm_joinRepresentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.norm_joinRepresentation

#check TopComb.EquivHopf.sphereActionHom_join
/-- info: 'TopComb.EquivHopf.sphereActionHom_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.sphereActionHom_join

#check TopComb.EquivHopf.sphereJoinMap_equivariant
/-- info: 'TopComb.EquivHopf.sphereJoinMap_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.sphereJoinMap_equivariant

-- TopComb.Index.EquivHopf.SupportedCap

#check TopComb.EquivHopf.capOnSupport

#check TopComb.EquivHopf.capOnSupport_naturality
/-- info: 'TopComb.EquivHopf.capOnSupport_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.capOnSupport_naturality

-- TopComb.Index.EquivHopf.TriadCap

#check TopComb.EquivHopf.IsExcisiveTriad

#check TopComb.EquivHopf.isExcisiveTriad_of_isOpen_in_union
/-- info: 'TopComb.EquivHopf.isExcisiveTriad_of_isOpen_in_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.isExcisiveTriad_of_isOpen_in_union

#check TopComb.EquivHopf.isExcisiveTriad_of_isOpen
/-- info: 'TopComb.EquivHopf.isExcisiveTriad_of_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.isExcisiveTriad_of_isOpen

#check TopComb.EquivHopf.smallTriadCap

#check TopComb.EquivHopf.smallTriadCap_naturality
/-- info: 'TopComb.EquivHopf.smallTriadCap_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.smallTriadCap_naturality

#check TopComb.EquivHopf.triadCap

#check TopComb.EquivHopf.smallToUnion_triadCap
/-- info: 'TopComb.EquivHopf.smallToUnion_triadCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.smallToUnion_triadCap

#check TopComb.EquivHopf.triadCap_naturality
/-- info: 'TopComb.EquivHopf.triadCap_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.triadCap_naturality

-- TopComb.Index.EquivHopf.TriadPairing

#check TopComb.EquivHopf.relativePairing_comp_cochain
/-- info: 'TopComb.EquivHopf.relativePairing_comp_cochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.relativePairing_comp_cochain

#check TopComb.EquivHopf.smallTriadCap_comp_singularKronecker
/-- info: 'TopComb.EquivHopf.smallTriadCap_comp_singularKronecker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.smallTriadCap_comp_singularKronecker

#check TopComb.EquivHopf.triadCap_comp_singularKronecker_of_isOpen_in_union
/-- info: 'TopComb.EquivHopf.triadCap_comp_singularKronecker_of_isOpen_in_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.triadCap_comp_singularKronecker_of_isOpen_in_union

#check TopComb.EquivHopf.triadCap_comp_singularKronecker
/-- info: 'TopComb.EquivHopf.triadCap_comp_singularKronecker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.triadCap_comp_singularKronecker

#check TopComb.EquivHopf.triadCap_pointCup
/-- info: 'TopComb.EquivHopf.triadCap_pointCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.triadCap_pointCup

-- TopComb.Index.EquivHopf.TubeClass

#check TopComb.EquivHopf.tubeCore

#check TopComb.EquivHopf.mapsTo_tubeCore_compl
/-- info: 'TopComb.EquivHopf.mapsTo_tubeCore_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.mapsTo_tubeCore_compl

#check TopComb.EquivHopf.tubeCoreIso

#check TopComb.EquivHopf.tubeClass

#check TopComb.EquivHopf.tubeClass_restrict
/-- info: 'TopComb.EquivHopf.tubeClass_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.tubeClass_restrict
