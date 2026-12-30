import TopComb.Probability.RandomGraph.TorsionFacetSymmetry
import TopComb.Probability.RandomGraph.TorsionExteriorFilling
import TopComb.Probability.RandomGraph.TorsionRandomModel
import TopComb.Probability.RandomGraph.TorsionPatternCriterion
import TopComb.Probability.RandomGraph.TorsionPatternPairs
import TopComb.Probability.RandomGraph.TorsionPatternMoments
import TopComb.Probability.RandomGraph.TorsionPatternLimit
import TopComb.Probability.RandomGraph.TorsionPatternJoin
import TopComb.Probability.RandomGraph.TorsionPentagonAllDimensions
import TopComb.Probability.RandomGraph.TorsionPentagonDimensionTwo
import TopComb.Probability.RandomGraph.TorsionCriticalDensity
import TopComb.Probability.RandomGraph.TorsionPrimeBlock
import TopComb.Probability.RandomGraph.TorsionPrimeOrders
import TopComb.Probability.RandomGraph.TorsionMinimalCocycles
import TopComb.Probability.RandomGraph.TorsionIsolatedRidges

/-! Axiom checks for the theorems on torsion in the random complexes of Linial and Meshulam: torsion
of order two in every dimension `d ≥ 2`, the critical density, torsion of every prime order in large
dimensions, cochains of minimal support, and the cohomology classes of isolated ridges. -/

/-- info: 'TopComb.LinialMeshulam.lmSimplicial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.lmSimplicial

/-- info: 'TopComb.LinialMeshulam.lmHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.lmHomology

/-- info: 'TopComb.LinialMeshulam.hasOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.hasOrder

/-- info: 'TopComb.LinialMeshulam.torsionFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.torsionFree

/-- info: 'TopComb.LinialMeshulam.disjoint_hasOrder_torsionFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.disjoint_hasOrder_torsionFree

/-- info: 'TopComb.LinialMeshulam.hasOrder_of_filled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.hasOrder_of_filled

/-- info: 'TopComb.LinialMeshulam.RidgePattern.goodProb_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.RidgePattern.goodProb_ge

/-- info: 'TopComb.LinialMeshulam.RidgePattern.sq_le_hasOrder_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.RidgePattern.sq_le_hasOrder_mul

/-- info: 'TopComb.LinialMeshulam.RidgePattern.exists_pair_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.RidgePattern.exists_pair_bound

/-- info: 'TopComb.LinialMeshulam.RidgePattern.eventually_le_hasOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.RidgePattern.eventually_le_hasOrder

/-- info: 'TopComb.LinialMeshulam.RidgePattern.tendsto_hasOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.RidgePattern.tendsto_hasOrder

/-- info: 'TopComb.LinialMeshulam.RidgePattern.sq_le_liminf_hasOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.RidgePattern.sq_le_liminf_hasOrder

/-- info: 'TopComb.LinialMeshulam.RidgePattern.join_integralKernelTrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.RidgePattern.join_integralKernelTrivial

/-- info: 'TopComb.LinialMeshulam.RidgePattern.join_isModularKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.RidgePattern.join_isModularKernel

/-- info: 'TopComb.LinialMeshulam.RidgePattern.join_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.RidgePattern.join_cover

/-- info: 'TopComb.LinialMeshulam.pentagon_integralKernelTrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.pentagon_integralKernelTrivial

/-- info: 'TopComb.LinialMeshulam.pentagonChain_isModularKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.pentagonChain_isModularKernel

/-- info: 'TopComb.LinialMeshulam.card_support_pentagon_boundary_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.card_support_pentagon_boundary_le

/-- info: 'TopComb.LinialMeshulam.tendsto_hasOrder_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.tendsto_hasOrder_two

/-- info: 'TopComb.LinialMeshulam.sq_le_liminf_hasOrder_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.sq_le_liminf_hasOrder_two

/-- info: 'TopComb.LinialMeshulam.card_pentagon_symmetries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.card_pentagon_symmetries

/-- info: 'TopComb.LinialMeshulam.tendsto_expected_isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.tendsto_expected_isolated

/-- info: 'TopComb.LinialMeshulam.sq_mul_le_liminf_hasOrder_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.sq_mul_le_liminf_hasOrder_two

/-- info: 'TopComb.LinialMeshulam.criticalRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.criticalRoot

/-- info: 'TopComb.LinialMeshulam.criticalDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.criticalDensity

/-- info: 'TopComb.LinialMeshulam.existsUnique_criticalRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.existsUnique_criticalRoot

/-- info: 'TopComb.LinialMeshulam.isCriticalRoot_criticalRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.isCriticalRoot_criticalRoot

/-- info: 'TopComb.LinialMeshulam.criticalDensity_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.criticalDensity_le

/-- info: 'TopComb.LinialMeshulam.criticalDensity_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.criticalDensity_lt

/-- info: 'TopComb.LinialMeshulam.criticalDensity_two_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.criticalDensity_two_lt

/-- info: 'TopComb.LinialMeshulam.TorsionConfinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.TorsionConfinement

/-- info: 'TopComb.LinialMeshulam.exists_pos_le_hasOrder_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.exists_pos_le_hasOrder_two

/-- info: 'TopComb.LinialMeshulam.not_tendsto_torsionFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.not_tendsto_torsionFree

/-- info: 'TopComb.LinialMeshulam.criticalDensity_two_lt_and_not_tendsto_torsionFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.criticalDensity_two_lt_and_not_tendsto_torsionFree

/-- info: 'TopComb.LinialMeshulam.not_torsionConfinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.not_torsionConfinement

/-- info: 'TopComb.LinialMeshulam.tendsto_torsionFree_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.tendsto_torsionFree_zero

/-- info: 'TopComb.LinialMeshulam.exists_triangles_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.exists_triangles_det

/-- info: 'TopComb.LinialMeshulam.RidgePattern.card_support_bd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.RidgePattern.card_support_bd_le

/-- info: 'TopComb.LinialMeshulam.RidgePattern.exists_prime_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.RidgePattern.exists_prime_pattern

/-- info: 'TopComb.LinialMeshulam.tendsto_hasOrder_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.tendsto_hasOrder_prime

/-- info: 'TopComb.LinialMeshulam.exists_forall_tendsto_hasOrder_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.exists_forall_tendsto_hasOrder_prime

/-- info: 'TopComb.LinialMeshulam.exists_forall_tendsto_hasOrder_primes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.exists_forall_tendsto_hasOrder_primes

/-- info: 'TopComb.LinialMeshulam.mul_card_support_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.mul_card_support_le

/-- info: 'TopComb.LinialMeshulam.coboundary_single_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.coboundary_single_eq_zero

/-- info: 'TopComb.LinialMeshulam.real_no_private_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.real_no_private_le

/-- info: 'TopComb.LinialMeshulam.tendsto_isolatedRidgesIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.tendsto_isolatedRidgesIndependent
