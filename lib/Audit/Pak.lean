import TopComb.Convex.BernsteinConcavity
import TopComb.Convex.ConcaveEnvelope
import TopComb.Convex.ConcaveMoment
import TopComb.Convex.ConcaveTail
import TopComb.Convex.LocalHyperbolicity
import TopComb.Convex.Network
import TopComb.Convex.NetworkAF
import TopComb.Convex.NetworkAFLimit
import TopComb.Convex.NetworkBalance
import TopComb.Convex.NetworkDegree
import TopComb.Convex.NetworkFaces
import TopComb.Convex.NetworkFacesClosed
import TopComb.Convex.NetworkFacesLink
import TopComb.Convex.NetworkMatrix
import TopComb.Convex.NetworkPlane
import TopComb.Convex.NetworkPlaneBasis
import TopComb.Convex.NetworkPlaneForm
import TopComb.Convex.NetworkRank
import TopComb.Geometry.AlmostDisjointTriangles
import TopComb.Geometry.AlmostDisjointTrianglesAngles
import TopComb.Geometry.AlmostDisjointTrianglesArray
import TopComb.Geometry.AlmostDisjointTrianglesDensity
import TopComb.Geometry.AlmostDisjointTrianglesGeneralPosition
import TopComb.Geometry.AlmostDisjointTrianglesGeometry
import TopComb.Geometry.AlmostDisjointTrianglesSeparation
import TopComb.Geometry.AlmostDisjointTrianglesStability
import TopComb.Geometry.RamseyTriangleAngles
import TopComb.Geometry.RamseyTriangleSphere
import TopComb.Geometry.RamseyTriangles
import TopComb.PosetSorting.CorrelationAlgebra
import TopComb.PosetSorting.CorrelationAvoidance
import TopComb.PosetSorting.CorrelationCovers
import TopComb.PosetSorting.CorrelationDeletion
import TopComb.PosetSorting.CorrelationEvents
import TopComb.PosetSorting.CorrelationInsertion
import TopComb.PosetSorting.CorrelationLower
import TopComb.PosetSorting.CorrelationLowerBasic
import TopComb.PosetSorting.CorrelationMoments
import TopComb.PosetSorting.CorrelationPairing
import TopComb.PosetSorting.CorrelationPositions
import TopComb.PosetSorting.CorrelationRanks
import TopComb.PosetSorting.CorrelationRatios
import TopComb.PosetSorting.CorrelationSubsets
import TopComb.PosetSorting.CorrelationSwap
import TopComb.PosetSorting.CorrelationUpper
import TopComb.PosetSorting.CorrelationVolume
import TopComb.PosetSorting.CorrelationWeighted
import TopComb.PosetSorting.CrossProductConverse
import TopComb.PosetSorting.CrossProductEquality
import TopComb.PosetSorting.CrossProductExpand
import TopComb.PosetSorting.CrossProductFlat
import TopComb.PosetSorting.CrossProductFlatStrict
import TopComb.PosetSorting.CrossProductLocal
import TopComb.PosetSorting.CrossProductMain
import TopComb.PosetSorting.CrossProductPositions
import TopComb.PosetSorting.CrossProductQuantitative
import TopComb.PosetSorting.CrossProductRatios
import TopComb.PosetSorting.CrossProductRelabeling
import TopComb.PosetSorting.CrossProductScalar
import TopComb.PosetSorting.CrossProductShrink
import TopComb.PosetSorting.CrossProductShrinkInterval
import TopComb.PosetSorting.CrossProductShrinkSlides
import TopComb.PosetSorting.CrossProductSupport
import TopComb.PosetSorting.CrossProductThin
import TopComb.PosetSorting.CrossProductTransfer
import TopComb.PosetSorting.CrossProductTransferExample
import TopComb.PosetSorting.GapAdmissible
import TopComb.PosetSorting.GapDegree
import TopComb.PosetSorting.GapForm
import TopComb.PosetSorting.GapFormDegree
import TopComb.PosetSorting.GapInequalities
import TopComb.PosetSorting.GapModel
import TopComb.PosetSorting.GapPoset
import TopComb.PosetSorting.GapProjection
import TopComb.PosetSorting.GapRankFiber
import TopComb.PosetSorting.GapRankJump
import TopComb.PosetSorting.GapRankSplit
import TopComb.PosetSorting.GapRankWord
import TopComb.PosetSorting.GapSupports
import TopComb.PosetSorting.GapWordLink
import TopComb.PosetSorting.GapWordRecurrence
import TopComb.PosetSorting.GapWordTies
import TopComb.PosetSorting.GeneralizedCrossProduct
import TopComb.PosetSorting.KahnSaks
import TopComb.PosetSorting.OrderIntervalSlices
import TopComb.PosetSorting.OrderPolytopeSlices
import TopComb.PosetSorting.OrderWeightedSlices
import TopComb.PosetSorting.StanleyTails
import TopComb.Probability.ColoredPercolation
import TopComb.Probability.ColoredPercolationCritical
import TopComb.Probability.ColoredPercolationGraphs
import TopComb.Probability.ColoredPercolationInfinite
import TopComb.Probability.ColoredPercolationMasked
import TopComb.Probability.ColoredPercolationParity
import TopComb.Probability.ColoredPercolationProduct
import TopComb.Probability.ColoredPercolationSites

/-! # Axiom checks for linear extensions, colored percolation and triangles in three-space -/

/-! ## Signed gaps in linear extensions -/

#check @TopComb.PosetSorting.position_lex_inl
/-- info: 'TopComb.PosetSorting.position_lex_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.position_lex_inl

#check @TopComb.PosetSorting.signedGapCount_lex
/-- info: 'TopComb.PosetSorting.signedGapCount_lex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.signedGapCount_lex

#check @TopComb.PosetSorting.exists_width_three_not_generalizedCrossProduct
/-- info: 'TopComb.PosetSorting.exists_width_three_not_generalizedCrossProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.exists_width_three_not_generalizedCrossProduct

/-! ## Colored percolation -/

#check @TopComb.ColoredPercolation.tripleSum_le
/-- info: 'TopComb.ColoredPercolation.tripleSum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.tripleSum_le

#check @TopComb.ColoredPercolation.pairwise_independent
/-- info: 'TopComb.ColoredPercolation.pairwise_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.pairwise_independent

#check @TopComb.ColoredPercolation.upward
/-- info: 'TopComb.ColoredPercolation.upward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.upward

#check @TopComb.ColoredPercolation.downward
/-- info: 'TopComb.ColoredPercolation.downward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.downward

/-! ## Superlevel sets and moments -/

#check @TopComb.concaveOn_concaveTail_rpow
/-- info: 'TopComb.concaveOn_concaveTail_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.concaveOn_concaveTail_rpow

#check @TopComb.integral_concaveTail
/-- info: 'TopComb.integral_concaveTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integral_concaveTail

#check @TopComb.two_mul_integral_mul_concaveTail
/-- info: 'TopComb.two_mul_integral_mul_concaveTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_mul_integral_mul_concaveTail

#check @TopComb.concave_moment
/-- info: 'TopComb.concave_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.concave_moment

#check @TopComb.concave_mixed_moment
/-- info: 'TopComb.concave_mixed_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.concave_mixed_moment

/-! ## Counts and correlations of linear extensions -/

#check @TopComb.PosetSorting.deletedCount_pos
/-- info: 'TopComb.PosetSorting.deletedCount_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.deletedCount_pos

#check @TopComb.PosetSorting.orderCount_fkg
/-- info: 'TopComb.PosetSorting.orderCount_fkg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.orderCount_fkg

#check @TopComb.PosetSorting.tendsto_orderCount
/-- info: 'TopComb.PosetSorting.tendsto_orderCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.tendsto_orderCount

#check @TopComb.PosetSorting.fishburn
/-- info: 'TopComb.PosetSorting.fishburn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.fishburn

#check @TopComb.PosetSorting.correlation_lower_ratio
/-- info: 'TopComb.PosetSorting.correlation_lower_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.correlation_lower_ratio

#check @TopComb.PosetSorting.volume_orderPolytope_minima
/-- info: 'TopComb.PosetSorting.volume_orderPolytope_minima' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.volume_orderPolytope_minima

#check @TopComb.PosetSorting.volume_orderPolytope_two_minima
/-- info: 'TopComb.PosetSorting.volume_orderPolytope_two_minima' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.volume_orderPolytope_two_minima

#check @TopComb.PosetSorting.correlation_upper_iff_moment
/-- info: 'TopComb.PosetSorting.correlation_upper_iff_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.correlation_upper_iff_moment

#check @TopComb.PosetSorting.correlation_upper
/-- info: 'TopComb.PosetSorting.correlation_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.correlation_upper

#check @TopComb.PosetSorting.correlation_ratio
/-- info: 'TopComb.PosetSorting.correlation_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.correlation_ratio

#check @TopComb.PosetSorting.card_linearExtensions_insertion
/-- info: 'TopComb.PosetSorting.card_linearExtensions_insertion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.card_linearExtensions_insertion

#check @TopComb.PosetSorting.correlation_first
/-- info: 'TopComb.PosetSorting.correlation_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.correlation_first

#check @TopComb.PosetSorting.correlation_positions
/-- info: 'TopComb.PosetSorting.correlation_positions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.correlation_positions

/-! ## Monochromatic or rainbow triangles -/

#check @TopComb.RamseyTriangle.exists_steps
/-- info: 'TopComb.RamseyTriangle.exists_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RamseyTriangle.exists_steps

#check @TopComb.RamseyTriangle.propagate_sphere
/-- info: 'TopComb.RamseyTriangle.propagate_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RamseyTriangle.propagate_sphere

#check @TopComb.RamseyTriangle.propagate_space
/-- info: 'TopComb.RamseyTriangle.propagate_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RamseyTriangle.propagate_space

#check @TopComb.RamseyTriangle.monochromatic_or_rainbow
/-- info: 'TopComb.RamseyTriangle.monochromatic_or_rainbow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RamseyTriangle.monochromatic_or_rainbow

#check @TopComb.RamseyTriangle.congruent_monochromatic_or_rainbow
/-- info: 'TopComb.RamseyTriangle.congruent_monochromatic_or_rainbow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RamseyTriangle.congruent_monochromatic_or_rainbow

/-! ## Almost disjoint triangles -/

#check @TopComb.AlmostDisjointTriangles.card_cells
/-- info: 'TopComb.AlmostDisjointTriangles.card_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlmostDisjointTriangles.card_cells

#check @TopComb.AlmostDisjointTriangles.separate
/-- info: 'TopComb.AlmostDisjointTriangles.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlmostDisjointTriangles.separate

#check @TopComb.AlmostDisjointTriangles.eventually_near
/-- info: 'TopComb.AlmostDisjointTriangles.eventually_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlmostDisjointTriangles.eventually_near

#check @TopComb.AlmostDisjointTriangles.almostDisjoint_cells
/-- info: 'TopComb.AlmostDisjointTriangles.almostDisjoint_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlmostDisjointTriangles.almostDisjoint_cells

#check @TopComb.AlmostDisjointTriangles.exists_almostDisjoint_triangles
/-- info: 'TopComb.AlmostDisjointTriangles.exists_almostDisjoint_triangles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlmostDisjointTriangles.exists_almostDisjoint_triangles

/-! ## Prescribed ranks and cross-product inequalities -/

#check @TopComb.PosetSorting.exists_linearExtension_positions_iff
/-- info: 'TopComb.PosetSorting.exists_linearExtension_positions_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.exists_linearExtension_positions_iff

#check @TopComb.PosetSorting.signedGapCount_pos_iff
/-- info: 'TopComb.PosetSorting.signedGapCount_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.signedGapCount_pos_iff

#check @TopComb.PosetSorting.signedGapCount_pos_iff_unrestricted
/-- info: 'TopComb.PosetSorting.signedGapCount_pos_iff_unrestricted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.signedGapCount_pos_iff_unrestricted

#check @TopComb.PosetSorting.signedGapCount_mul_eq_zero
/-- info: 'TopComb.PosetSorting.signedGapCount_mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.signedGapCount_mul_eq_zero

#check @TopComb.PosetSorting.signedGapCount_mul_eq_of_comparable
/-- info: 'TopComb.PosetSorting.signedGapCount_mul_eq_of_comparable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.signedGapCount_mul_eq_of_comparable

#check @TopComb.PosetSorting.crossProduct_eq_of_zero_chain
/-- info: 'TopComb.PosetSorting.crossProduct_eq_of_zero_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.crossProduct_eq_of_zero_chain

#check @TopComb.PosetSorting.crossProduct_eq_of_zero
/-- info: 'TopComb.PosetSorting.crossProduct_eq_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.crossProduct_eq_of_zero

#check @TopComb.PosetSorting.positionCount_le_prev_factor
/-- info: 'TopComb.PosetSorting.positionCount_le_prev_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.positionCount_le_prev_factor

#check @TopComb.PosetSorting.positionCount_le_next_factor
/-- info: 'TopComb.PosetSorting.positionCount_le_next_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.positionCount_le_next_factor

#check @TopComb.PosetSorting.positionCount_le_prev
/-- info: 'TopComb.PosetSorting.positionCount_le_prev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.positionCount_le_prev

#check @TopComb.PosetSorting.positionCount_le_next
/-- info: 'TopComb.PosetSorting.positionCount_le_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.positionCount_le_next

#check @TopComb.PosetSorting.positionCount_sq_le
/-- info: 'TopComb.PosetSorting.positionCount_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.positionCount_sq_le

#check @TopComb.PosetSorting.GeneralizedCrossProduct.cpc
/-- info: 'TopComb.PosetSorting.GeneralizedCrossProduct.cpc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.GeneralizedCrossProduct.cpc

#check @TopComb.PosetSorting.GeneralizedCrossProduct.cpc1
/-- info: 'TopComb.PosetSorting.GeneralizedCrossProduct.cpc1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.GeneralizedCrossProduct.cpc1

#check @TopComb.PosetSorting.GeneralizedCrossProduct.cpc2
/-- info: 'TopComb.PosetSorting.GeneralizedCrossProduct.cpc2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.GeneralizedCrossProduct.cpc2

#check @TopComb.PosetSorting.crossProductVariants_of_generalized
/-- info: 'TopComb.PosetSorting.crossProductVariants_of_generalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.crossProductVariants_of_generalized

#check @TopComb.PosetSorting.exists_width_three_signedGap_table
/-- info: 'TopComb.PosetSorting.exists_width_three_signedGap_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.exists_width_three_signedGap_table

#check @TopComb.PosetSorting.exists_width_three_not_crossProductTwo
/-- info: 'TopComb.PosetSorting.exists_width_three_not_crossProductTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.exists_width_three_not_crossProductTwo

#check @TopComb.PosetSorting.exists_width_three_not_crossProductOne
/-- info: 'TopComb.PosetSorting.exists_width_three_not_crossProductOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.exists_width_three_not_crossProductOne

/-! ## Parity inequalities -/

#check @TopComb.ColoredPercolation.cubeConv_antitone
/-- info: 'TopComb.ColoredPercolation.cubeConv_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.cubeConv_antitone

#check @TopComb.ColoredPercolation.parity_independent
/-- info: 'TopComb.ColoredPercolation.parity_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.parity_independent

#check @TopComb.ColoredPercolation.parity_downward
/-- info: 'TopComb.ColoredPercolation.parity_downward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.parity_downward

/-! ## Countable products and random graphs -/

#check @TopComb.ColoredPercolation.Product.pairwise_independent
/-- info: 'TopComb.ColoredPercolation.Product.pairwise_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.pairwise_independent

#check @TopComb.ColoredPercolation.Product.colors_cut
/-- info: 'TopComb.ColoredPercolation.Product.colors_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.colors_cut

#check @TopComb.ColoredPercolation.Product.half_cut
/-- info: 'TopComb.ColoredPercolation.Product.half_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.half_cut

#check @TopComb.ColoredPercolation.Product.upward
/-- info: 'TopComb.ColoredPercolation.Product.upward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.upward

#check @TopComb.ColoredPercolation.Product.downward
/-- info: 'TopComb.ColoredPercolation.Product.downward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.downward

#check @TopComb.ColoredPercolation.Product.cube_le_joint_le_square
/-- info: 'TopComb.ColoredPercolation.Product.cube_le_joint_le_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.cube_le_joint_le_square

#check @TopComb.ColoredPercolation.Product.six_vertices
/-- info: 'TopComb.ColoredPercolation.Product.six_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.six_vertices

#check @TopComb.ColoredPercolation.Product.connected_bounds
/-- info: 'TopComb.ColoredPercolation.Product.connected_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.connected_bounds

#check @TopComb.ColoredPercolation.Product.triangleFree_bounds
/-- info: 'TopComb.ColoredPercolation.Product.triangleFree_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.triangleFree_bounds

#check @TopComb.ColoredPercolation.Product.three_infiniteClusters
/-- info: 'TopComb.ColoredPercolation.Product.three_infiniteClusters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.three_infiniteClusters

#check @TopComb.ColoredPercolation.Product.infiniteCluster_bounds
/-- info: 'TopComb.ColoredPercolation.Product.infiniteCluster_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.infiniteCluster_bounds

/-! ## Five-color percolation -/

#check @TopComb.ColoredPercolation.Product.mask_law
/-- info: 'TopComb.ColoredPercolation.Product.mask_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.mask_law

#check @TopComb.ColoredPercolation.Product.label_law
/-- info: 'TopComb.ColoredPercolation.Product.label_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.label_law

#check @TopComb.ColoredPercolation.Product.label_probability
/-- info: 'TopComb.ColoredPercolation.Product.label_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.label_probability

#check @TopComb.ColoredPercolation.Product.diamond_probability
/-- info: 'TopComb.ColoredPercolation.Product.diamond_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.diamond_probability

#check @TopComb.ColoredPercolation.Product.maskedEvent_zero_iff
/-- info: 'TopComb.ColoredPercolation.Product.maskedEvent_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.maskedEvent_zero_iff

#check @TopComb.ColoredPercolation.Product.coloredCritical_eq
/-- info: 'TopComb.ColoredPercolation.Product.coloredCritical_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.coloredCritical_eq

#check @TopComb.ColoredPercolation.Product.infiniteCluster_critical
/-- info: 'TopComb.ColoredPercolation.Product.infiniteCluster_critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.infiniteCluster_critical

#check @TopComb.ColoredPercolation.Product.maskedEvent_moment_bounds
/-- info: 'TopComb.ColoredPercolation.Product.maskedEvent_moment_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.maskedEvent_moment_bounds

#check @TopComb.ColoredPercolation.Product.maskedEvent_bounds
/-- info: 'TopComb.ColoredPercolation.Product.maskedEvent_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.maskedEvent_bounds

#check @TopComb.ColoredPercolation.Product.infiniteCluster_masked_bounds
/-- info: 'TopComb.ColoredPercolation.Product.infiniteCluster_masked_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.infiniteCluster_masked_bounds

#check @TopComb.ColoredPercolation.Product.masked_edge_probabilities
/-- info: 'TopComb.ColoredPercolation.Product.masked_edge_probabilities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.masked_edge_probabilities

#check @TopComb.ColoredPercolation.Product.masked_edge_not_independent
/-- info: 'TopComb.ColoredPercolation.Product.masked_edge_not_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.masked_edge_not_independent

#check @TopComb.ColoredPercolation.Product.masked_edge_excess
/-- info: 'TopComb.ColoredPercolation.Product.masked_edge_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.masked_edge_excess

/-! ## Site percolation -/

#check @TopComb.ColoredPercolation.Product.siteConnects_open
/-- info: 'TopComb.ColoredPercolation.Product.siteConnects_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.siteConnects_open

#check @TopComb.ColoredPercolation.Product.siteInfiniteCluster_iff
/-- info: 'TopComb.ColoredPercolation.Product.siteInfiniteCluster_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.siteInfiniteCluster_iff

#check @TopComb.ColoredPercolation.Product.siteInfiniteCluster_upper
/-- info: 'TopComb.ColoredPercolation.Product.siteInfiniteCluster_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.siteInfiniteCluster_upper

#check @TopComb.ColoredPercolation.Product.measurable_siteInfiniteCluster
/-- info: 'TopComb.ColoredPercolation.Product.measurable_siteInfiniteCluster' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.measurable_siteInfiniteCluster

#check @TopComb.ColoredPercolation.Product.maskedEvent_le_half_of_requires
/-- info: 'TopComb.ColoredPercolation.Product.maskedEvent_le_half_of_requires' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.maskedEvent_le_half_of_requires

#check @TopComb.ColoredPercolation.Product.siteInfiniteCluster_bounds
/-- info: 'TopComb.ColoredPercolation.Product.siteInfiniteCluster_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.siteInfiniteCluster_bounds

#check @TopComb.ColoredPercolation.Product.siteInfiniteCluster_masked_bounds
/-- info: 'TopComb.ColoredPercolation.Product.siteInfiniteCluster_masked_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.siteInfiniteCluster_masked_bounds

#check @TopComb.ColoredPercolation.Product.siteInfiniteCluster_critical
/-- info: 'TopComb.ColoredPercolation.Product.siteInfiniteCluster_critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoredPercolation.Product.siteInfiniteCluster_critical

/-! ## Concave roots and the initial coefficients -/

#check @TopComb.Bernstein.first_log_concave
/-- info: 'TopComb.Bernstein.first_log_concave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bernstein.first_log_concave

#check @TopComb.concave_envelope
/-- info: 'TopComb.concave_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.concave_envelope

/-! ## Moments and the first two positions -/

#check @TopComb.PosetSorting.correlation_covariance
/-- info: 'TopComb.PosetSorting.correlation_covariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.correlation_covariance

#check @TopComb.PosetSorting.correlation_positions_lt_two
/-- info: 'TopComb.PosetSorting.correlation_positions_lt_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.correlation_positions_lt_two

#check @TopComb.PosetSorting.correlation_second_moment
/-- info: 'TopComb.PosetSorting.correlation_second_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.correlation_second_moment

#check @TopComb.PosetSorting.correlation_second_moment_eq_one_iff
/-- info: 'TopComb.PosetSorting.correlation_second_moment_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.correlation_second_moment_eq_one_iff

#check @TopComb.PosetSorting.concaveTail_minCoord
/-- info: 'TopComb.PosetSorting.concaveTail_minCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.concaveTail_minCoord

#check @TopComb.PosetSorting.avoidCount_two
/-- info: 'TopComb.PosetSorting.avoidCount_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.avoidCount_two

#check @TopComb.PosetSorting.correlation_avoidance
/-- info: 'TopComb.PosetSorting.correlation_avoidance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.correlation_avoidance

#check @TopComb.PosetSorting.correlation_misses
/-- info: 'TopComb.PosetSorting.correlation_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.correlation_misses

#check @TopComb.PosetSorting.correlation_hits
/-- info: 'TopComb.PosetSorting.correlation_hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.correlation_hits

#check @TopComb.PosetSorting.correlation_hit_second
/-- info: 'TopComb.PosetSorting.correlation_hit_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.correlation_hit_second

#check @TopComb.PosetSorting.correlation_first_two
/-- info: 'TopComb.PosetSorting.correlation_first_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.correlation_first_two

/-! ## Weighted slices and the pairing -/

#check @TopComb.PosetSorting.volume_many_in_interval
/-- info: 'TopComb.PosetSorting.volume_many_in_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.volume_many_in_interval

#check @TopComb.PosetSorting.volume_two_in_interval
/-- info: 'TopComb.PosetSorting.volume_two_in_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.volume_two_in_interval

#check @TopComb.PosetSorting.Slice.volume_three
/-- info: 'TopComb.PosetSorting.Slice.volume_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.Slice.volume_three

#check @TopComb.PosetSorting.Slice.simple_upper
/-- info: 'TopComb.PosetSorting.Slice.simple_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.Slice.simple_upper

#check @TopComb.PosetSorting.Slice.simple_lower
/-- info: 'TopComb.PosetSorting.Slice.simple_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.Slice.simple_lower

#check @TopComb.PosetSorting.Slice.weighted_bound
/-- info: 'TopComb.PosetSorting.Slice.weighted_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.Slice.weighted_bound

#check @TopComb.PosetSorting.sum_nextMin_swap
/-- info: 'TopComb.PosetSorting.sum_nextMin_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.sum_nextMin_swap

#check @TopComb.PosetSorting.pairing_comm
/-- info: 'TopComb.PosetSorting.pairing_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.pairing_comm

#check @TopComb.PosetSorting.sum_sq_sub_sum_max_eq_pairing
/-- info: 'TopComb.PosetSorting.sum_sq_sub_sum_max_eq_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.sum_sq_sub_sum_max_eq_pairing

#check @TopComb.PosetSorting.pairing_bound_of_unit
/-- info: 'TopComb.PosetSorting.pairing_bound_of_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.pairing_bound_of_unit

#check @TopComb.PosetSorting.hyperbolic_of_linear_bound
/-- info: 'TopComb.PosetSorting.hyperbolic_of_linear_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.hyperbolic_of_linear_bound

#check @TopComb.PosetSorting.correlation_three_algebra
/-- info: 'TopComb.PosetSorting.correlation_three_algebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.correlation_three_algebra

#check @TopComb.PosetSorting.pairing_bound
/-- info: 'TopComb.PosetSorting.pairing_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.pairing_bound

#check @TopComb.PosetSorting.pairing_hyperbolic
/-- info: 'TopComb.PosetSorting.pairing_hyperbolic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.pairing_hyperbolic

/-! ## Two and three subsets of minimal elements -/

#check @TopComb.PosetSorting.pairing_weight_self
/-- info: 'TopComb.PosetSorting.pairing_weight_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.pairing_weight_self

#check @TopComb.PosetSorting.pairing_weight_of_disjoint
/-- info: 'TopComb.PosetSorting.pairing_weight_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.pairing_weight_of_disjoint

#check @TopComb.PosetSorting.pairProb_comm
/-- info: 'TopComb.PosetSorting.pairProb_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.pairProb_comm

#check @TopComb.PosetSorting.correlation_two_subsets
/-- info: 'TopComb.PosetSorting.correlation_two_subsets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.correlation_two_subsets

#check @TopComb.PosetSorting.correlation_three_subsets
/-- info: 'TopComb.PosetSorting.correlation_three_subsets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.correlation_three_subsets

#check @TopComb.PosetSorting.pairProb_pos
/-- info: 'TopComb.PosetSorting.pairProb_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.pairProb_pos

#check @TopComb.PosetSorting.correlation_three_ratios
/-- info: 'TopComb.PosetSorting.correlation_three_ratios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.correlation_three_ratios

#check @TopComb.PosetSorting.card_linearExtensions_initial_pair
/-- info: 'TopComb.PosetSorting.card_linearExtensions_initial_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.card_linearExtensions_initial_pair

#check @TopComb.PosetSorting.pairProb_initial_pair
/-- info: 'TopComb.PosetSorting.pairProb_initial_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.pairProb_initial_pair

#check @TopComb.PosetSorting.pairProb_singleton_eq_deleted
/-- info: 'TopComb.PosetSorting.pairProb_singleton_eq_deleted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.pairProb_singleton_eq_deleted

#check @TopComb.PosetSorting.deleted_le_pairProb_upperClosure
/-- info: 'TopComb.PosetSorting.deleted_le_pairProb_upperClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.deleted_le_pairProb_upperClosure

#check @TopComb.PosetSorting.correlation_two_covers
/-- info: 'TopComb.PosetSorting.correlation_two_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.correlation_two_covers

#check @TopComb.PosetSorting.correlation_three_min_cover
/-- info: 'TopComb.PosetSorting.correlation_three_min_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.correlation_three_min_cover

/-! ## Walks on a sphere -/

#check @TopComb.RamseyTriangle.exists_odd_closed_walk
/-- info: 'TopComb.RamseyTriangle.exists_odd_closed_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RamseyTriangle.exists_odd_closed_walk

#check @TopComb.RamseyTriangle.exists_equal_chord_walk
/-- info: 'TopComb.RamseyTriangle.exists_equal_chord_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RamseyTriangle.exists_equal_chord_walk

/-! ## Perturbation into general position -/

#check @TopComb.AlmostDisjointTriangles.GeneralPosition.affineIndependent
/-- info: 'TopComb.AlmostDisjointTriangles.GeneralPosition.affineIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlmostDisjointTriangles.GeneralPosition.affineIndependent

#check @TopComb.AlmostDisjointTriangles.dense_affineIndepOn
/-- info: 'TopComb.AlmostDisjointTriangles.dense_affineIndepOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlmostDisjointTriangles.dense_affineIndepOn

#check @TopComb.AlmostDisjointTriangles.exists_generalPosition
/-- info: 'TopComb.AlmostDisjointTriangles.exists_generalPosition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlmostDisjointTriangles.exists_generalPosition

#check @TopComb.AlmostDisjointTriangles.AlmostDisjoint.eventually
/-- info: 'TopComb.AlmostDisjointTriangles.AlmostDisjoint.eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlmostDisjointTriangles.AlmostDisjoint.eventually

#check @TopComb.AlmostDisjointTriangles.NearEquilateral.eventually
/-- info: 'TopComb.AlmostDisjointTriangles.NearEquilateral.eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlmostDisjointTriangles.NearEquilateral.eventually

#check @TopComb.AlmostDisjointTriangles.exists_almostDisjoint_triangles_generalPosition
/-- info: 'TopComb.AlmostDisjointTriangles.exists_almostDisjoint_triangles_generalPosition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlmostDisjointTriangles.exists_almostDisjoint_triangles_generalPosition

/-! ## Alexandrov–Fenchel for difference constraints -/

#check @TopComb.Network.local_hyperbolicity
/-- info: 'TopComb.Network.local_hyperbolicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Network.local_hyperbolicity

#check @TopComb.Network.link_balance
/-- info: 'TopComb.Network.link_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Network.link_balance

#check @TopComb.Network.degree_at
/-- info: 'TopComb.Network.degree_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Network.degree_at

#check @TopComb.Network.degree_translate
/-- info: 'TopComb.Network.degree_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Network.degree_translate

#check @TopComb.Network.degree_swap
/-- info: 'TopComb.Network.degree_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Network.degree_swap

#check @TopComb.Network.degree_pos
/-- info: 'TopComb.Network.degree_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Network.degree_pos

#check @TopComb.Network.simple_refinement
/-- info: 'TopComb.Network.simple_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Network.simple_refinement

#check @TopComb.Network.link_connected
/-- info: 'TopComb.Network.link_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Network.link_connected

#check @TopComb.Network.plane_hyperbolicity
/-- info: 'TopComb.Network.plane_hyperbolicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Network.plane_hyperbolicity

#check @TopComb.Network.degree_af
/-- info: 'TopComb.Network.degree_af' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Network.degree_af

#check @TopComb.Network.degree_af_limit
/-- info: 'TopComb.Network.degree_af_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Network.degree_af_limit

#check @TopComb.Network.degree_nonneg
/-- info: 'TopComb.Network.degree_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Network.degree_nonneg

#check @TopComb.Network.degree_linear
/-- info: 'TopComb.Network.degree_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Network.degree_linear

#check @TopComb.Network.degree_quadratic
/-- info: 'TopComb.Network.degree_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Network.degree_quadratic

/-! ## Mixed degrees count extensions -/

#check @TopComb.PosetSorting.GapModel.word_recurrence
/-- info: 'TopComb.PosetSorting.GapModel.word_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.GapModel.word_recurrence

#check @TopComb.PosetSorting.GapModel.face_projection
/-- info: 'TopComb.PosetSorting.GapModel.face_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.GapModel.face_projection

#check @TopComb.PosetSorting.GapModel.word_recurrence_of_simple
/-- info: 'TopComb.PosetSorting.GapModel.word_recurrence_of_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.GapModel.word_recurrence_of_simple

#check @TopComb.PosetSorting.GapModel.weight_link_sum
/-- info: 'TopComb.PosetSorting.GapModel.weight_link_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.GapModel.weight_link_sum

#check @TopComb.PosetSorting.GapModel.word_link_recurrence
/-- info: 'TopComb.PosetSorting.GapModel.word_link_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.GapModel.word_link_recurrence

#check @TopComb.PosetSorting.GapModel.card_words_zero
/-- info: 'TopComb.PosetSorting.GapModel.card_words_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.GapModel.card_words_zero

#check @TopComb.PosetSorting.GapPoset.card_words
/-- info: 'TopComb.PosetSorting.GapPoset.card_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.GapPoset.card_words

#check @TopComb.PosetSorting.GapModel.degree_words
/-- info: 'TopComb.PosetSorting.GapModel.degree_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.GapModel.degree_words

#check @TopComb.PosetSorting.GapModel.Resolution.form
/-- info: 'TopComb.PosetSorting.GapModel.Resolution.form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.GapModel.Resolution.form

#check @TopComb.PosetSorting.gapForm_degree
/-- info: 'TopComb.PosetSorting.gapForm_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.gapForm_degree

#check @TopComb.PosetSorting.hasGapForm
/-- info: 'TopComb.PosetSorting.hasGapForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.hasGapForm

/-! ## Bounds on consecutive gaps -/

#check @TopComb.PosetSorting.signedGapCount_shrink_factor
/-- info: 'TopComb.PosetSorting.signedGapCount_shrink_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.signedGapCount_shrink_factor

#check @TopComb.PosetSorting.signedGapCount_shrink
/-- info: 'TopComb.PosetSorting.signedGapCount_shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.signedGapCount_shrink

#check @TopComb.PosetSorting.signedGapCount_expand_factor
/-- info: 'TopComb.PosetSorting.signedGapCount_expand_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.signedGapCount_expand_factor

#check @TopComb.PosetSorting.signedGapCount_expand
/-- info: 'TopComb.PosetSorting.signedGapCount_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.signedGapCount_expand

#check @TopComb.PosetSorting.signedGapCount_transfer_factor
/-- info: 'TopComb.PosetSorting.signedGapCount_transfer_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.signedGapCount_transfer_factor

#check @TopComb.PosetSorting.signedGapCount_transfer
/-- info: 'TopComb.PosetSorting.signedGapCount_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.signedGapCount_transfer

#check @TopComb.PosetSorting.signedGapCount_transfer_dual
/-- info: 'TopComb.PosetSorting.signedGapCount_transfer_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.signedGapCount_transfer_dual

#check @TopComb.PosetSorting.signedGapCount_transfer_bounded
/-- info: 'TopComb.PosetSorting.signedGapCount_transfer_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.signedGapCount_transfer_bounded

#check @TopComb.PosetSorting.exists_transfer_interval_counterexample
/-- info: 'TopComb.PosetSorting.exists_transfer_interval_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.exists_transfer_interval_counterexample

#check @TopComb.PosetSorting.signedGapCount_sq_le
/-- info: 'TopComb.PosetSorting.signedGapCount_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.signedGapCount_sq_le

#check @TopComb.PosetSorting.signedGapCount_sq_le_bounded
/-- info: 'TopComb.PosetSorting.signedGapCount_sq_le_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.signedGapCount_sq_le_bounded

#check @TopComb.PosetSorting.GapThin.sq_le
/-- info: 'TopComb.PosetSorting.GapThin.sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.GapThin.sq_le

#check @TopComb.PosetSorting.GapThin.transfer
/-- info: 'TopComb.PosetSorting.GapThin.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.GapThin.transfer

#check @TopComb.PosetSorting.GapFlat.sq_le
/-- info: 'TopComb.PosetSorting.GapFlat.sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.GapFlat.sq_le

#check @TopComb.PosetSorting.GapFlat.transfer
/-- info: 'TopComb.PosetSorting.GapFlat.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.GapFlat.transfer

#check @TopComb.PosetSorting.signedGapCount_shrink_factor_diff
/-- info: 'TopComb.PosetSorting.signedGapCount_shrink_factor_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.signedGapCount_shrink_factor_diff

#check @TopComb.PosetSorting.signedGapCount_expand_factor_of_inside_diff
/-- info: 'TopComb.PosetSorting.signedGapCount_expand_factor_of_inside_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.signedGapCount_expand_factor_of_inside_diff

/-! ## Cross-product inequalities -/

#check @TopComb.PosetSorting.crossProduct_half
/-- info: 'TopComb.PosetSorting.crossProduct_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.crossProduct_half

#check @TopComb.PosetSorting.crossProduct_quantitative
/-- info: 'TopComb.PosetSorting.crossProduct_quantitative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.crossProduct_quantitative

#check @TopComb.PosetSorting.crossProduct_both_strong
/-- info: 'TopComb.PosetSorting.crossProduct_both_strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.crossProduct_both_strong

#check @TopComb.PosetSorting.crossProduct_thin_flat
/-- info: 'TopComb.PosetSorting.crossProduct_thin_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.crossProduct_thin_flat

#check @TopComb.PosetSorting.crossProduct_converse
/-- info: 'TopComb.PosetSorting.crossProduct_converse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.crossProduct_converse

#check @TopComb.PosetSorting.crossProduct_two_of_three
/-- info: 'TopComb.PosetSorting.crossProduct_two_of_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.crossProduct_two_of_three

#check @TopComb.PosetSorting.crossProduct_flat_strict
/-- info: 'TopComb.PosetSorting.crossProduct_flat_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.crossProduct_flat_strict

/-! ## Log-concavity of gaps, positions and avoidance probabilities -/

#check @TopComb.PosetSorting.kahnSaks
/-- info: 'TopComb.PosetSorting.kahnSaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.kahnSaks

#check @TopComb.PosetSorting.stanley
/-- info: 'TopComb.PosetSorting.stanley' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.stanley

#check @TopComb.PosetSorting.stanley_prob
/-- info: 'TopComb.PosetSorting.stanley_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.stanley_prob

#check @TopComb.PosetSorting.RankGap.positionCount_belowSet
/-- info: 'TopComb.PosetSorting.RankGap.positionCount_belowSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.RankGap.positionCount_belowSet

#check @TopComb.PosetSorting.avoidCount_logConcave
/-- info: 'TopComb.PosetSorting.avoidCount_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.avoidCount_logConcave

#check @TopComb.PosetSorting.avoidance_logConcave
/-- info: 'TopComb.PosetSorting.avoidance_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.avoidance_logConcave

#check @TopComb.PosetSorting.stanley_tail
/-- info: 'TopComb.PosetSorting.stanley_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.stanley_tail

#check @TopComb.PosetSorting.stanley_hit_second
/-- info: 'TopComb.PosetSorting.stanley_hit_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.stanley_hit_second

#check @TopComb.PosetSorting.stanley_miss
/-- info: 'TopComb.PosetSorting.stanley_miss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSorting.stanley_miss
