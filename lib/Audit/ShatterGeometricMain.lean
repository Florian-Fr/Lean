import TopComb.AlgebraicHelly.ShatterFiniteChains
import TopComb.AlgebraicHelly.ShatterHomologyRanks
import TopComb.AlgebraicHelly.ShatterSingularChains
import TopComb.AlgebraicHelly.ShatterOpenApproximation
import TopComb.AlgebraicHelly.ShatterSingularHomology
import TopComb.AlgebraicHelly.ShatterBettiCount
import TopComb.AlgebraicHelly.ShatterFractionalBound
import TopComb.AlgebraicHelly.ShatterDiagramCochains
import TopComb.AlgebraicHelly.ShatterSingularBicomplex
import TopComb.AlgebraicHelly.ShatterWitnessRank
import TopComb.AlgebraicHelly.ShatterDualCohomology
import TopComb.AlgebraicHelly.ShatterGeometricRanks
import TopComb.AlgebraicHelly.ShatterOpenFiniteHomology
import TopComb.AlgebraicHelly.ShatterGeometricTransfer
import TopComb.AlgebraicHelly.ShatterFractionalHelly
import TopComb.AlgebraicHelly.ShatterBottomPageZero
import TopComb.AlgebraicHelly.ShatterDepth
import TopComb.AlgebraicHelly.ShatterBaseChange
import TopComb.AlgebraicHelly.ShatterOpenSupportVanishing
import TopComb.AlgebraicHelly.ShatterReducedBetti
import TopComb.AlgebraicHelly.ShatterHellyMain
import TopComb.AlgebraicHelly.ShatterPolynomialHelly
import TopComb.AlgebraicHelly.ShatterTotalBetti
import TopComb.AlgebraicHelly.ShatterKoszulFiniteWeight
import TopComb.AlgebraicHelly.ShatterKoszulGradedAction
import TopComb.AlgebraicHelly.ShatterKoszulAnnihilation
import TopComb.AlgebraicHelly.ShatterIteratedKoszul
import TopComb.AlgebraicHelly.ShatterCoordinateStrandTotal
import TopComb.AlgebraicHelly.ShatterPartialUpperWeight
import TopComb.AlgebraicHelly.ShatterVandermondeWeight
import TopComb.Leray.ShatterAdjustedComplement

/-! # Exact axiom guards for the geometric, cohomological and final polynomial Helly statements. -/

#check TopComb.AlgebraicHelly.exists_finite_submodule_lift

/-- info: 'TopComb.AlgebraicHelly.exists_finite_submodule_lift' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.exists_finite_submodule_lift

#check TopComb.AlgebraicHelly.SubchainDiagram

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram

#check TopComb.AlgebraicHelly.SubchainDiagram.exists_boundary_enlargement

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.exists_boundary_enlargement' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.exists_boundary_enlargement

#check TopComb.AlgebraicHelly.SubchainDiagram.exists_boundary_stages

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.exists_boundary_stages' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.exists_boundary_stages

#check TopComb.AlgebraicHelly.SubchainDiagram.ambientCycles

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.ambientCycles' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.ambientCycles

#check TopComb.AlgebraicHelly.SubchainDiagram.cycleSpace

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.cycleSpace' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.cycleSpace

#check TopComb.AlgebraicHelly.SubchainDiagram.boundarySpace

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.boundarySpace' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.boundarySpace

#check TopComb.AlgebraicHelly.SubchainDiagram.boundarySpace_le_cycleSpace

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.boundarySpace_le_cycleSpace' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.boundarySpace_le_cycleSpace

#check TopComb.AlgebraicHelly.SubchainDiagram.cycleBoundaries

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.cycleBoundaries' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.cycleBoundaries

#check TopComb.AlgebraicHelly.SubchainDiagram.homologySpace

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.homologySpace' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.homologySpace

#check TopComb.AlgebraicHelly.SubchainDiagram.cycleSpace_mono

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.cycleSpace_mono' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.cycleSpace_mono

#check TopComb.AlgebraicHelly.SubchainDiagram.boundarySpace_mono

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.boundarySpace_mono' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.boundarySpace_mono

#check TopComb.AlgebraicHelly.SubchainDiagram.homologyMap

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.homologyMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.homologyMap

#check TopComb.AlgebraicHelly.SubchainDiagram.homologyMap_eq_zero_of_boundary_elimination

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.homologyMap_eq_zero_of_boundary_elimination' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.homologyMap_eq_zero_of_boundary_elimination

#check TopComb.AlgebraicHelly.SubchainDiagram.finrank_homologyMap_le_ambient

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.finrank_homologyMap_le_ambient' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.finrank_homologyMap_le_ambient

#check TopComb.AlgebraicHelly.SubchainDiagram.finrank_dual_homologyMap_le

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.finrank_dual_homologyMap_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.finrank_dual_homologyMap_le

#check TopComb.AlgebraicHelly.SingularChainSpace

/-- info: 'TopComb.AlgebraicHelly.SingularChainSpace' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SingularChainSpace

#check TopComb.AlgebraicHelly.supportedSingularChains

/-- info: 'TopComb.AlgebraicHelly.supportedSingularChains' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.supportedSingularChains

#check TopComb.AlgebraicHelly.supportedSingularChains_mono

/-- info: 'TopComb.AlgebraicHelly.supportedSingularChains_mono' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.supportedSingularChains_mono

#check TopComb.AlgebraicHelly.supportedSingularChains_boundary

/-- info: 'TopComb.AlgebraicHelly.supportedSingularChains_boundary' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.supportedSingularChains_boundary

#check TopComb.AlgebraicHelly.familyIntersection

/-- info: 'TopComb.AlgebraicHelly.familyIntersection' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.familyIntersection

#check TopComb.AlgebraicHelly.familyIntersection_antitone

/-- info: 'TopComb.AlgebraicHelly.familyIntersection_antitone' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.familyIntersection_antitone

#check TopComb.AlgebraicHelly.singularIntersectionDiagram

/-- info: 'TopComb.AlgebraicHelly.singularIntersectionDiagram' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.singularIntersectionDiagram

#check TopComb.AlgebraicHelly.ShatterNonemptyIntersections

/-- info: 'TopComb.AlgebraicHelly.ShatterNonemptyIntersections' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterNonemptyIntersections

#check TopComb.AlgebraicHelly.shatterWitness

/-- info: 'TopComb.AlgebraicHelly.shatterWitness' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatterWitness

#check TopComb.AlgebraicHelly.shatterWitness_mem

/-- info: 'TopComb.AlgebraicHelly.shatterWitness_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatterWitness_mem

#check TopComb.AlgebraicHelly.shatterWitnessChain

/-- info: 'TopComb.AlgebraicHelly.shatterWitnessChain' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatterWitnessChain

#check TopComb.AlgebraicHelly.shatterWitnessChainsAt

/-- info: 'TopComb.AlgebraicHelly.shatterWitnessChainsAt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatterWitnessChainsAt

#check TopComb.AlgebraicHelly.witnessSubchainDiagram

/-- info: 'TopComb.AlgebraicHelly.witnessSubchainDiagram' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.witnessSubchainDiagram

#check TopComb.AlgebraicHelly.witnessSubchainDiagram_fg

/-- info: 'TopComb.AlgebraicHelly.witnessSubchainDiagram_fg' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.witnessSubchainDiagram_fg

#check TopComb.AlgebraicHelly.witnessSubchainDiagram_le

/-- info: 'TopComb.AlgebraicHelly.witnessSubchainDiagram_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.witnessSubchainDiagram_le

#check TopComb.AlgebraicHelly.exists_witness_chain

/-- info: 'TopComb.AlgebraicHelly.exists_witness_chain' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.exists_witness_chain

#check TopComb.AlgebraicHelly.exists_compact_singular_support

/-- info: 'TopComb.AlgebraicHelly.exists_compact_singular_support' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.exists_compact_singular_support

#check TopComb.AlgebraicHelly.exists_singular_boundary_stages

/-- info: 'TopComb.AlgebraicHelly.exists_singular_boundary_stages' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.exists_singular_boundary_stages

#check TopComb.AlgebraicHelly.exists_compact_diagram_support

/-- info: 'TopComb.AlgebraicHelly.exists_compact_diagram_support' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.exists_compact_diagram_support

#check TopComb.AlgebraicHelly.exists_open_diagram_approximation

/-- info: 'TopComb.AlgebraicHelly.exists_open_diagram_approximation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.exists_open_diagram_approximation

#check TopComb.AlgebraicHelly.shatterSubtypeInclusion

/-- info: 'TopComb.AlgebraicHelly.shatterSubtypeInclusion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatterSubtypeInclusion

#check TopComb.AlgebraicHelly.subtypePushforward_injective

/-- info: 'TopComb.AlgebraicHelly.subtypePushforward_injective' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.subtypePushforward_injective

#check TopComb.AlgebraicHelly.subtypePushforward_range

/-- info: 'TopComb.AlgebraicHelly.subtypePushforward_range' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.subtypePushforward_range

#check TopComb.AlgebraicHelly.supportedSetDiagram

/-- info: 'TopComb.AlgebraicHelly.supportedSetDiagram' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.supportedSetDiagram

#check TopComb.AlgebraicHelly.subtypePushforward_cycle

/-- info: 'TopComb.AlgebraicHelly.subtypePushforward_cycle' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.subtypePushforward_cycle

#check TopComb.AlgebraicHelly.subtypeCycleEquiv

/-- info: 'TopComb.AlgebraicHelly.subtypeCycleEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.subtypeCycleEquiv

#check TopComb.AlgebraicHelly.subtypeCycleEquiv_boundary_iff

/-- info: 'TopComb.AlgebraicHelly.subtypeCycleEquiv_boundary_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.subtypeCycleEquiv_boundary_iff

#check TopComb.AlgebraicHelly.quotientEquivOfMatchedSubmodules

/-- info: 'TopComb.AlgebraicHelly.quotientEquivOfMatchedSubmodules' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.quotientEquivOfMatchedSubmodules

#check TopComb.AlgebraicHelly.quotientEquivOfSurj

/-- info: 'TopComb.AlgebraicHelly.quotientEquivOfSurj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.quotientEquivOfSurj

#check TopComb.AlgebraicHelly.supportedHomologyEquiv

/-- info: 'TopComb.AlgebraicHelly.supportedHomologyEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.supportedHomologyEquiv

#check TopComb.AlgebraicHelly.finrank_supportedHomology

/-- info: 'TopComb.AlgebraicHelly.finrank_supportedHomology' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.finrank_supportedHomology

#check TopComb.AlgebraicHelly.ShatterDegree

/-- info: 'TopComb.AlgebraicHelly.ShatterDegree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterDegree

#check TopComb.AlgebraicHelly.shatterWordExponent

/-- info: 'TopComb.AlgebraicHelly.shatterWordExponent' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatterWordExponent

#check TopComb.AlgebraicHelly.shatterWordExponent_surj

/-- info: 'TopComb.AlgebraicHelly.shatterWordExponent_surj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatterWordExponent_surj

#check TopComb.AlgebraicHelly.card_shatterDegree_le_pow

/-- info: 'TopComb.AlgebraicHelly.card_shatterDegree_le_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.card_shatterDegree_le_pow

#check TopComb.AlgebraicHelly.shatterDegree_support_card_le

/-- info: 'TopComb.AlgebraicHelly.shatterDegree_support_card_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatterDegree_support_card_le

#check TopComb.AlgebraicHelly.shatterFaceExponent

/-- info: 'TopComb.AlgebraicHelly.shatterFaceExponent' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatterFaceExponent

#check TopComb.AlgebraicHelly.shatterFaceExponent_support

/-- info: 'TopComb.AlgebraicHelly.shatterFaceExponent_support' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatterFaceExponent_support

#check TopComb.AlgebraicHelly.shatterDegreeMap

/-- info: 'TopComb.AlgebraicHelly.shatterDegreeMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatterDegreeMap

#check TopComb.AlgebraicHelly.shatterDegreeRangeEquiv

/-- info: 'TopComb.AlgebraicHelly.shatterDegreeRangeEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatterDegreeRangeEquiv

#check TopComb.AlgebraicHelly.finrank_shatterDegreeMap

/-- info: 'TopComb.AlgebraicHelly.finrank_shatterDegreeMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.finrank_shatterDegreeMap

#check TopComb.AlgebraicHelly.finrank_shatterDegreeMap_le

/-- info: 'TopComb.AlgebraicHelly.finrank_shatterDegreeMap_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.finrank_shatterDegreeMap_le

#check TopComb.AlgebraicHelly.card_intersecting_faces_le_degree_rank

/-- info: 'TopComb.AlgebraicHelly.card_intersecting_faces_le_degree_rank' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.card_intersecting_faces_le_degree_rank

#check TopComb.AlgebraicHelly.shatter_rank_sum_le

/-- info: 'TopComb.AlgebraicHelly.shatter_rank_sum_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatter_rank_sum_le

#check TopComb.AlgebraicHelly.shatter_fractional_depth

/-- info: 'TopComb.AlgebraicHelly.shatter_fractional_depth' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatter_fractional_depth

#check TopComb.AlgebraicHelly.SubchainDiagram.effectiveSpace

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.effectiveSpace' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.effectiveSpace

#check TopComb.AlgebraicHelly.SubchainDiagram.effectiveSpace_le

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.effectiveSpace_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.effectiveSpace_le

#check TopComb.AlgebraicHelly.SubchainDiagram.effectiveSpace_empty

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.effectiveSpace_empty' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.effectiveSpace_empty

#check TopComb.AlgebraicHelly.SubchainDiagram.effectiveRestriction

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.effectiveRestriction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.effectiveRestriction

#check TopComb.AlgebraicHelly.SubchainDiagram.effectiveRestriction_nonempty

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.effectiveRestriction_nonempty' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.effectiveRestriction_nonempty

#check TopComb.AlgebraicHelly.SubchainDiagram.effectiveRestriction_refl

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.effectiveRestriction_refl' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.effectiveRestriction_refl

#check TopComb.AlgebraicHelly.SubchainDiagram.effectiveRestriction_comp

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.effectiveRestriction_comp' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.effectiveRestriction_comp

#check TopComb.AlgebraicHelly.SubchainDiagram.effectiveBoundary

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.effectiveBoundary' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.effectiveBoundary

#check TopComb.AlgebraicHelly.SubchainDiagram.effectiveBoundary_val

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.effectiveBoundary_val' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.effectiveBoundary_val

#check TopComb.AlgebraicHelly.SubchainDiagram.effectiveBoundary_restriction

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.effectiveBoundary_restriction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.effectiveBoundary_restriction

#check TopComb.AlgebraicHelly.SubchainDiagram.effectiveBoundary_sq

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.effectiveBoundary_sq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.effectiveBoundary_sq

#check TopComb.AlgebraicHelly.SubchainDiagram.dualRestrictionDiagram

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.dualRestrictionDiagram' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.dualRestrictionDiagram

#check TopComb.AlgebraicHelly.SubchainDiagram.dualRestrictionDiagram_empty

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.dualRestrictionDiagram_empty' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.dualRestrictionDiagram_empty

#check TopComb.AlgebraicHelly.SubchainDiagram.dualRestrictionDifferential

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.dualRestrictionDifferential' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.dualRestrictionDifferential

#check TopComb.AlgebraicHelly.SubchainDiagram.dualRestrictionDifferential_sq

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.dualRestrictionDifferential_sq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.dualRestrictionDifferential_sq

#check TopComb.AlgebraicHelly.SubchainDiagram.effectiveInclusion

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.effectiveInclusion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.effectiveInclusion

#check TopComb.AlgebraicHelly.SubchainDiagram.effectiveInclusion_val

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.effectiveInclusion_val' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.effectiveInclusion_val

#check TopComb.AlgebraicHelly.SubchainDiagram.effectiveInclusion_restriction

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.effectiveInclusion_restriction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.effectiveInclusion_restriction

#check TopComb.AlgebraicHelly.SubchainDiagram.effectiveInclusion_boundary

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.effectiveInclusion_boundary' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.effectiveInclusion_boundary

#check TopComb.AlgebraicHelly.SubchainDiagram.dualRestrictionMap

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.dualRestrictionMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.dualRestrictionMap

#check TopComb.AlgebraicHelly.SubchainDiagram.dualRestrictionMap_differential

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.dualRestrictionMap_differential' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.dualRestrictionMap_differential

#check TopComb.AlgebraicHelly.SubchainDiagram.dualNatCochains

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.dualNatCochains' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.dualNatCochains

#check TopComb.AlgebraicHelly.SubchainDiagram.dualNatCochainsMap

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.dualNatCochainsMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.dualNatCochainsMap

#check TopComb.AlgebraicHelly.singularRestrictionCochains

/-- info: 'TopComb.AlgebraicHelly.singularRestrictionCochains' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.singularRestrictionCochains

#check TopComb.AlgebraicHelly.finiteRestrictionCochains

/-- info: 'TopComb.AlgebraicHelly.finiteRestrictionCochains' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.finiteRestrictionCochains

#check TopComb.AlgebraicHelly.shatterSingularAugmentation

/-- info: 'TopComb.AlgebraicHelly.shatterSingularAugmentation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatterSingularAugmentation

#check TopComb.AlgebraicHelly.shatterSingularAugmentation_single

/-- info: 'TopComb.AlgebraicHelly.shatterSingularAugmentation_single' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatterSingularAugmentation_single

#check TopComb.AlgebraicHelly.shatterSingularAugmentation_boundary

/-- info: 'TopComb.AlgebraicHelly.shatterSingularAugmentation_boundary' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatterSingularAugmentation_boundary

#check TopComb.AlgebraicHelly.homologyAugmentationOfMap

/-- info: 'TopComb.AlgebraicHelly.homologyAugmentationOfMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.homologyAugmentationOfMap

#check TopComb.AlgebraicHelly.homologyAugmentationOfMap_mk

/-- info: 'TopComb.AlgebraicHelly.homologyAugmentationOfMap_mk' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.homologyAugmentationOfMap_mk

#check TopComb.AlgebraicHelly.homologyDual_rank_pos_of_augmentation

/-- info: 'TopComb.AlgebraicHelly.homologyDual_rank_pos_of_augmentation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.homologyDual_rank_pos_of_augmentation

#check TopComb.AlgebraicHelly.shatter_witness_dual_rank_pos

/-- info: 'TopComb.AlgebraicHelly.shatter_witness_dual_rank_pos' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatter_witness_dual_rank_pos

#check TopComb.AlgebraicHelly.SubchainDiagram.supportDualComplex

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.supportDualComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.supportDualComplex

#check TopComb.AlgebraicHelly.SubchainDiagram.supportChainInclusion

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.supportChainInclusion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.supportChainInclusion

#check TopComb.AlgebraicHelly.SubchainDiagram.supportChainEquiv

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.supportChainEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.supportChainEquiv

#check TopComb.AlgebraicHelly.SubchainDiagram.supportDualEval

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.supportDualEval' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.supportDualEval

#check TopComb.AlgebraicHelly.SubchainDiagram.supportDualEval_apply

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.supportDualEval_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.supportDualEval_apply

#check TopComb.AlgebraicHelly.SubchainDiagram.originalBoundary

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.originalBoundary' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.originalBoundary

#check TopComb.AlgebraicHelly.SubchainDiagram.supportDualCoordinate_d

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.supportDualCoordinate_d' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.supportDualCoordinate_d

#check TopComb.AlgebraicHelly.SubchainDiagram.supportDualEval_d

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.supportDualEval_d' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.supportDualEval_d

#check TopComb.AlgebraicHelly.SubchainDiagram.cycleToOriginal

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.cycleToOriginal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.cycleToOriginal

#check TopComb.AlgebraicHelly.SubchainDiagram.supportDualCycle_kills_boundary

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.supportDualCycle_kills_boundary' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.supportDualCycle_kills_boundary

#check TopComb.AlgebraicHelly.SubchainDiagram.supportDualCycleMap

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.supportDualCycleMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.supportDualCycleMap

#check TopComb.AlgebraicHelly.SubchainDiagram.supportDualCycleMap_mk

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.supportDualCycleMap_mk' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.supportDualCycleMap_mk

#check TopComb.AlgebraicHelly.SubchainDiagram.supportDualCycleMap_surjective

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.supportDualCycleMap_surjective' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.supportDualCycleMap_surjective

#check TopComb.AlgebraicHelly.SubchainDiagram.shatter_dual_factors

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.shatter_dual_factors' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.shatter_dual_factors

#check TopComb.AlgebraicHelly.SubchainDiagram.supportDualCycleMap_ker

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.supportDualCycleMap_ker' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.supportDualCycleMap_ker

#check TopComb.AlgebraicHelly.SubchainDiagram.shatterEquivOfSameKernel

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.shatterEquivOfSameKernel' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.shatterEquivOfSameKernel

#check TopComb.AlgebraicHelly.SubchainDiagram.shatterEquivOfSameKernel_apply

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.shatterEquivOfSameKernel_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.shatterEquivOfSameKernel_apply

#check TopComb.AlgebraicHelly.SubchainDiagram.supportDualHomologyEquiv

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.supportDualHomologyEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.supportDualHomologyEquiv

#check TopComb.AlgebraicHelly.SubchainDiagram.supportDualHomologyEquiv_pi

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.supportDualHomologyEquiv_pi' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.supportDualHomologyEquiv_pi

#check TopComb.AlgebraicHelly.SubchainDiagram.supportDualMap

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.supportDualMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.supportDualMap

#check TopComb.AlgebraicHelly.SubchainDiagram.supportDualHomologyEquiv_natural

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.supportDualHomologyEquiv_natural' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.supportDualHomologyEquiv_natural

#check TopComb.AlgebraicHelly.SubchainDiagram.shatterRangeEquivOfConj

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.shatterRangeEquivOfConj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.shatterRangeEquivOfConj

#check TopComb.AlgebraicHelly.SubchainDiagram.finrank_supportDualMap

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.finrank_supportDualMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.finrank_supportDualMap

#check TopComb.AlgebraicHelly.SubchainDiagram.finite_supportDualHomology

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.finite_supportDualHomology' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.finite_supportDualHomology

#check TopComb.AlgebraicHelly.SubchainDiagram.subsingleton_supportDualHomology_empty

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.subsingleton_supportDualHomology_empty' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.subsingleton_supportDualHomology_empty

#check TopComb.AlgebraicHelly.SubchainDiagram.subsingleton_supportDualHomology_negative

/-- info: 'TopComb.AlgebraicHelly.SubchainDiagram.subsingleton_supportDualHomology_negative' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.SubchainDiagram.subsingleton_supportDualHomology_negative

#check TopComb.AlgebraicHelly.intersectionHomology

/-- info: 'TopComb.AlgebraicHelly.intersectionHomology' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.intersectionHomology

#check TopComb.AlgebraicHelly.intersectionHomologyEquiv

/-- info: 'TopComb.AlgebraicHelly.intersectionHomologyEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.intersectionHomologyEquiv

#check TopComb.AlgebraicHelly.finrank_supportMap_le_betti

/-- info: 'TopComb.AlgebraicHelly.finrank_supportMap_le_betti' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.finrank_supportMap_le_betti

#check TopComb.AlgebraicHelly.finrank_supportMap_witness

/-- info: 'TopComb.AlgebraicHelly.finrank_supportMap_witness' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.finrank_supportMap_witness

#check TopComb.AlgebraicHelly.exists_geometric_rank_stages

/-- info: 'TopComb.AlgebraicHelly.exists_geometric_rank_stages' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.exists_geometric_rank_stages

#check TopComb.AlgebraicHelly.intersection_finite_open_convex

/-- info: 'TopComb.AlgebraicHelly.intersection_finite_open_convex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.intersection_finite_open_convex

#check TopComb.AlgebraicHelly.finiteCWType_intersection_open_balls

/-- info: 'TopComb.AlgebraicHelly.finiteCWType_intersection_open_balls' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.finiteCWType_intersection_open_balls

#check TopComb.AlgebraicHelly.finite_open_supportCohomology

/-- info: 'TopComb.AlgebraicHelly.finite_open_supportCohomology' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.finite_open_supportCohomology

#check TopComb.AlgebraicHelly.FamilyChainDiagram

/-- info: 'TopComb.AlgebraicHelly.FamilyChainDiagram' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.FamilyChainDiagram

#check TopComb.AlgebraicHelly.shatter_stage_le

/-- info: 'TopComb.AlgebraicHelly.shatter_stage_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatter_stage_le

#check TopComb.AlgebraicHelly.stageCochains

/-- info: 'TopComb.AlgebraicHelly.stageCochains' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.stageCochains

#check TopComb.AlgebraicHelly.stageMap

/-- info: 'TopComb.AlgebraicHelly.stageMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.stageMap

#check TopComb.AlgebraicHelly.stageBottom_map_comp

/-- info: 'TopComb.AlgebraicHelly.stageBottom_map_comp' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.stageBottom_map_comp

#check TopComb.AlgebraicHelly.stageBottom_map_zero

/-- info: 'TopComb.AlgebraicHelly.stageBottom_map_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.stageBottom_map_zero

#check TopComb.AlgebraicHelly.preStageMap

/-- info: 'TopComb.AlgebraicHelly.preStageMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.preStageMap

#check TopComb.AlgebraicHelly.stage_supportComposite_eq_direct

/-- info: 'TopComb.AlgebraicHelly.stage_supportComposite_eq_direct' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.stage_supportComposite_eq_direct

#check TopComb.AlgebraicHelly.finite_stageCohomology

/-- info: 'TopComb.AlgebraicHelly.finite_stageCohomology' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.finite_stageCohomology

#check TopComb.AlgebraicHelly.OpenSource

/-- info: 'TopComb.AlgebraicHelly.OpenSource' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.OpenSource

#check TopComb.AlgebraicHelly.intersectingFaces

/-- info: 'TopComb.AlgebraicHelly.intersectingFaces' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.intersectingFaces

#check TopComb.AlgebraicHelly.OpenSourcePageZero

/-- info: 'TopComb.AlgebraicHelly.OpenSourcePageZero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.OpenSourcePageZero

#check TopComb.AlgebraicHelly.shatter_arbitrary_faces_bound

/-- info: 'TopComb.AlgebraicHelly.shatter_arbitrary_faces_bound' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatter_arbitrary_faces_bound

#check TopComb.AlgebraicHelly.openSource_leftmost_zero

/-- info: 'TopComb.AlgebraicHelly.openSource_leftmost_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.openSource_leftmost_zero

#check TopComb.AlgebraicHelly.shatter_pageZero_congr

/-- info: 'TopComb.AlgebraicHelly.shatter_pageZero_congr' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatter_pageZero_congr

#check TopComb.AlgebraicHelly.openSourcePageZero_of_totalZero

/-- info: 'TopComb.AlgebraicHelly.openSourcePageZero_of_totalZero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.openSourcePageZero_of_totalZero

#check TopComb.AlgebraicHelly.shatterDepth

/-- info: 'TopComb.AlgebraicHelly.shatterDepth' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatterDepth

#check TopComb.AlgebraicHelly.shatterDepth_le

/-- info: 'TopComb.AlgebraicHelly.shatterDepth_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatterDepth_le

#check TopComb.AlgebraicHelly.card_le_shatterDepth

/-- info: 'TopComb.AlgebraicHelly.card_le_shatterDepth' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.card_le_shatterDepth

#check TopComb.AlgebraicHelly.exists_shatterDepth

/-- info: 'TopComb.AlgebraicHelly.exists_shatterDepth' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.exists_shatterDepth

#check TopComb.AlgebraicHelly.shatterDepth_eq_of_nerve_eq

/-- info: 'TopComb.AlgebraicHelly.shatterDepth_eq_of_nerve_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatterDepth_eq_of_nerve_eq

#check TopComb.AlgebraicHelly.shatter_fractionalHelly_of_totalZero

/-- info: 'TopComb.AlgebraicHelly.shatter_fractionalHelly_of_totalZero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatter_fractionalHelly_of_totalZero

#check TopComb.AlgebraicHelly.fieldHomology

/-- info: 'TopComb.AlgebraicHelly.fieldHomology' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.fieldHomology

#check TopComb.AlgebraicHelly.shatterHomologyBaseChange

/-- info: 'TopComb.AlgebraicHelly.shatterHomologyBaseChange' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatterHomologyBaseChange

#check TopComb.AlgebraicHelly.shatter_finrank_baseChange

/-- info: 'TopComb.AlgebraicHelly.shatter_finrank_baseChange' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatter_finrank_baseChange

#check TopComb.AlgebraicHelly.shatter_finite_baseChange

/-- info: 'TopComb.AlgebraicHelly.shatter_finite_baseChange' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatter_finite_baseChange

#check TopComb.AlgebraicHelly.openSource_support_high_zero

/-- info: 'TopComb.AlgebraicHelly.openSource_support_high_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.openSource_support_high_zero

#check TopComb.AlgebraicHelly.shatterSupportedSingularChains_empty

/-- info: 'TopComb.AlgebraicHelly.shatterSupportedSingularChains_empty' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatterSupportedSingularChains_empty

#check TopComb.AlgebraicHelly.openSource_support_zero_above_depth

/-- info: 'TopComb.AlgebraicHelly.openSource_support_zero_above_depth' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.openSource_support_zero_above_depth

#check TopComb.AlgebraicHelly.reducedIntersectionHomology

/-- info: 'TopComb.AlgebraicHelly.reducedIntersectionHomology' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.reducedIntersectionHomology

#check TopComb.AlgebraicHelly.finite_intersectionHomology_of_reduced

/-- info: 'TopComb.AlgebraicHelly.finite_intersectionHomology_of_reduced' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.finite_intersectionHomology_of_reduced

#check TopComb.AlgebraicHelly.finrank_intersectionHomology_le_reduced_add_one

/-- info: 'TopComb.AlgebraicHelly.finrank_intersectionHomology_le_reduced_add_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.finrank_intersectionHomology_le_reduced_add_one

#check TopComb.AlgebraicHelly.openSource_vandermonde_weight

/-- info: 'TopComb.AlgebraicHelly.openSource_vandermonde_weight' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.openSource_vandermonde_weight

#check TopComb.AlgebraicHelly.shatter_fractionalHelly_charTwo

/-- info: 'TopComb.AlgebraicHelly.shatter_fractionalHelly_charTwo' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatter_fractionalHelly_charTwo

#check TopComb.AlgebraicHelly.shatter_fractionalHelly_modTwo

/-- info: 'TopComb.AlgebraicHelly.shatter_fractionalHelly_modTwo' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatter_fractionalHelly_modTwo

#check TopComb.AlgebraicHelly.shatter_fractionalHelly_reducedModTwo

/-- info: 'TopComb.AlgebraicHelly.shatter_fractionalHelly_reducedModTwo' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatter_fractionalHelly_reducedModTwo

#check TopComb.AlgebraicHelly.shatter_fractionalHelly_polynomial

/-- info: 'TopComb.AlgebraicHelly.shatter_fractionalHelly_polynomial' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatter_fractionalHelly_polynomial

#check TopComb.AlgebraicHelly.shatterE2OfFiltration

/-- info: 'TopComb.AlgebraicHelly.shatterE2OfFiltration' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatterE2OfFiltration

#check TopComb.AlgebraicHelly.shatter_top_survivor_total

/-- info: 'TopComb.AlgebraicHelly.shatter_top_survivor_total' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatter_top_survivor_total

#check TopComb.AlgebraicHelly.shatter_exists_max_weight

/-- info: 'TopComb.AlgebraicHelly.shatter_exists_max_weight' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatter_exists_max_weight

#check TopComb.AlgebraicHelly.shatter_weight_bound_of_top_page

/-- info: 'TopComb.AlgebraicHelly.shatter_weight_bound_of_top_page' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatter_weight_bound_of_top_page

#check TopComb.Leray.ShatterKoszul.RestrictionDiagram.groupMul

/-- info: 'TopComb.Leray.ShatterKoszul.RestrictionDiagram.groupMul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ShatterKoszul.RestrictionDiagram.groupMul

#check TopComb.Leray.ShatterKoszul.RestrictionDiagram.groupMul_commute

/-- info: 'TopComb.Leray.ShatterKoszul.RestrictionDiagram.groupMul_commute' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ShatterKoszul.RestrictionDiagram.groupMul_commute

#check TopComb.Leray.ShatterKoszul.RestrictionDiagram.groupMul_linearKoszulD

/-- info: 'TopComb.Leray.ShatterKoszul.RestrictionDiagram.groupMul_linearKoszulD' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ShatterKoszul.RestrictionDiagram.groupMul_linearKoszulD

#check TopComb.Leray.ShatterKoszul.RestrictionDiagram.Hom.mapLinearKoszulGroup_groupMul

/-- info: 'TopComb.Leray.ShatterKoszul.RestrictionDiagram.Hom.mapLinearKoszulGroup_groupMul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ShatterKoszul.RestrictionDiagram.Hom.mapLinearKoszulGroup_groupMul

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayMul

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayMul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayMul

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayMul_fixed

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayMul_fixed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayMul_fixed

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayMul_v

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayMul_v' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayMul_v

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayMul_h

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayMul_h' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayMul_h

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayMul_commute

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayMul_commute' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayMul_commute

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.linearKoszulMul

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.linearKoszulMul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.linearKoszulMul

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.linearKoszulMul_totalMap_commute

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.linearKoszulMul_totalMap_commute' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.linearKoszulMul_totalMap_commute

#check TopComb.Leray.ShatterKoszul.RestrictionDiagram.wedgeSlot

/-- info: 'TopComb.Leray.ShatterKoszul.RestrictionDiagram.wedgeSlot' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ShatterKoszul.RestrictionDiagram.wedgeSlot

#check TopComb.Leray.ShatterKoszul.RestrictionDiagram.wedgeGroup

/-- info: 'TopComb.Leray.ShatterKoszul.RestrictionDiagram.wedgeGroup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ShatterKoszul.RestrictionDiagram.wedgeGroup

#check TopComb.Leray.ShatterKoszul.RestrictionDiagram.wedgeSlot_boundary

/-- info: 'TopComb.Leray.ShatterKoszul.RestrictionDiagram.wedgeSlot_boundary' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ShatterKoszul.RestrictionDiagram.wedgeSlot_boundary

#check TopComb.Leray.ShatterKoszul.RestrictionDiagram.Hom.mapLinearKoszulGroup_wedgeGroup

/-- info: 'TopComb.Leray.ShatterKoszul.RestrictionDiagram.Hom.mapLinearKoszulGroup_wedgeGroup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ShatterKoszul.RestrictionDiagram.Hom.mapLinearKoszulGroup_wedgeGroup

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayWedge

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayWedge' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayWedge

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayWedge_fixed

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayWedge_fixed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayWedge_fixed

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayWedge_v

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayWedge_v' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayWedge_v

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayWedge_h

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayWedge_h' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.arrayWedge_h

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.bicomplexWedge

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.bicomplexWedge' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.bicomplexWedge

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.bicomplexWedge_diag

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.bicomplexWedge_diag' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.bicomplexWedge_diag

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.bicomplexWedge_D

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.bicomplexWedge_D' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.bicomplexWedge_D

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.linearKoszulMul_parameter_homology_zero

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.linearKoszulMul_parameter_homology_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.linearKoszulMul_parameter_homology_zero

#check TopComb.AlgebraicHelly.ShatterGradedCochains

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains

#check TopComb.AlgebraicHelly.ShatterGradedCochains.Array

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.Array' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.Array

#check TopComb.AlgebraicHelly.ShatterGradedCochains.Group

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.Group' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.Group

#check TopComb.AlgebraicHelly.ShatterGradedCochains.V

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.V' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.V

#check TopComb.AlgebraicHelly.ShatterGradedCochains.H

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.H' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.H

#check TopComb.AlgebraicHelly.ShatterGradedCochains.V_sq

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.V_sq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.V_sq

#check TopComb.AlgebraicHelly.ShatterGradedCochains.H_sq

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.H_sq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.H_sq

#check TopComb.AlgebraicHelly.ShatterGradedCochains.VH_commute

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.VH_commute' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.VH_commute

#check TopComb.AlgebraicHelly.ShatterGradedCochains.V_group

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.V_group' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.V_group

#check TopComb.AlgebraicHelly.ShatterGradedCochains.H_group

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.H_group' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.H_group

#check TopComb.AlgebraicHelly.ShatterGradedCochains.bicomplex

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.bicomplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.bicomplex

#check TopComb.AlgebraicHelly.ShatterGradedCochains.zero_columns

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.zero_columns' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.zero_columns

#check TopComb.AlgebraicHelly.ShatterGradedCochains.finite_filtration

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.finite_filtration' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.finite_filtration

#check TopComb.AlgebraicHelly.ShatterGradedCochains.ColumnIndex

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.ColumnIndex' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.ColumnIndex

#check TopComb.AlgebraicHelly.ShatterGradedCochains.groupEval

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.groupEval' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.groupEval

#check TopComb.AlgebraicHelly.ShatterGradedCochains.groupEval_bijective

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.groupEval_bijective' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.groupEval_bijective

#check TopComb.AlgebraicHelly.ShatterGradedCochains.columnTermEval

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.columnTermEval' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.columnTermEval

#check TopComb.AlgebraicHelly.ShatterGradedCochains.columnTermEval_bijective

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.columnTermEval_bijective' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.columnTermEval_bijective

#check TopComb.AlgebraicHelly.ShatterGradedCochains.columnEval

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.columnEval' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.columnEval

#check TopComb.AlgebraicHelly.ShatterGradedCochains.firstPageEquiv

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.firstPageEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.firstPageEquiv

#check TopComb.AlgebraicHelly.ShatterGradedCochains.firstPage_zero_high_weight

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.firstPage_zero_high_weight' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.firstPage_zero_high_weight

#check TopComb.AlgebraicHelly.ShatterGradedCochains.firstPage_nontrivial_top

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.firstPage_nontrivial_top' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.firstPage_nontrivial_top

#check TopComb.AlgebraicHelly.ShatterGradedCochains.maximal_weight_survives

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.maximal_weight_survives' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.maximal_weight_survives

#check TopComb.AlgebraicHelly.ShatterGradedCochains.weight_bound

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.weight_bound' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.weight_bound

#check TopComb.AlgebraicHelly.ShatterGradedCochains.horizontal_zero

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.horizontal_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.horizontal_zero

#check TopComb.AlgebraicHelly.ShatterGradedCochains.nontrivial_total_of_zero_horizontal

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.nontrivial_total_of_zero_horizontal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.nontrivial_total_of_zero_horizontal

#check TopComb.AlgebraicHelly.ShatterGradedCochains.nontrivial_total_of_zero_mul

/-- info: 'TopComb.AlgebraicHelly.ShatterGradedCochains.nontrivial_total_of_zero_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterGradedCochains.nontrivial_total_of_zero_mul

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.partialKoszulGraded

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.partialKoszulGraded' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.partialKoszulGraded

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.StrandArray

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.StrandArray' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.StrandArray

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.StrandDiag

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.StrandDiag' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.StrandDiag

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandV

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandV' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandV

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandH

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandH' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandH

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandD

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandD' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandD

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandV_sq

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandV_sq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandV_sq

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandH_sq

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandH_sq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandH_sq

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandVH_commute

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandVH_commute' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandVH_commute

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandD_sq

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandD_sq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandD_sq

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandD_diag

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandD_diag' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandD_diag

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandTotal

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandTotal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandTotal

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandTotal_d_apply

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandTotal_d_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandTotal_d_apply

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.koszulGradeContract

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.koszulGradeContract' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.koszulGradeContract

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandContract

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandContract' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandContract

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandContract_diag

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandContract_diag' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandContract_diag

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.cubeToKoszul_natural

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.cubeToKoszul_natural' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.cubeToKoszul_natural

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandV_contract

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandV_contract' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandV_contract

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.koszulBoundary_grade_zero

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.koszulBoundary_grade_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.koszulBoundary_grade_zero

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.koszulGradeContract_toCube

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.koszulGradeContract_toCube' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.koszulGradeContract_toCube

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandH_contract

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandH_contract' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandH_contract

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandD_contract

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandD_contract' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandD_contract

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandTotal_repeated_acyclic

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandTotal_repeated_acyclic' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandTotal_repeated_acyclic

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.extractStrand

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.extractStrand' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.extractStrand

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.extractStrand_apply

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.extractStrand_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.extractStrand_apply

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.extractStrand_zero

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.extractStrand_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.extractStrand_zero

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.assembleStrands

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.assembleStrands' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.assembleStrands

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.assemble_extract

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.assemble_extract' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.assemble_extract

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.extract_assemble

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.extract_assemble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.extract_assemble

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.extractStrand_diag

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.extractStrand_diag' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.extractStrand_diag

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.assembleStrands_diag

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.assembleStrands_diag' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.assembleStrands_diag

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.extractStrand_v

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.extractStrand_v' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.extractStrand_v

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.extractStrand_h

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.extractStrand_h' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.extractStrand_h

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.extractStrand_D

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.extractStrand_D' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.extractStrand_D

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandProjection

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandProjection' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandProjection

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandProjection_bijective

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandProjection_bijective' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.strandProjection_bijective

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.coordinateTotalHomologyEquiv

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.coordinateTotalHomologyEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.coordinateTotalHomologyEquiv

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.coordinateTotal_high_degree_acyclic

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.coordinateTotal_high_degree_acyclic' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.coordinateTotal_high_degree_acyclic

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.partialKoszul_upper_cohomology

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.partialKoszul_upper_cohomology' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.partialKoszul_upper_cohomology

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.partialKoszul_upper_weight

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.partialKoszul_upper_weight' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.partialKoszul_upper_weight

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.vandermonde_local_high_degree

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.vandermonde_local_high_degree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.vandermonde_local_high_degree

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.vandermonde_high_degree

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.vandermonde_high_degree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.vandermonde_high_degree

#check TopComb.AlgebraicHelly.ShatterRestrictionCochains.vandermonde_weight_acyclic

/-- info: 'TopComb.AlgebraicHelly.ShatterRestrictionCochains.vandermonde_weight_acyclic' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.ShatterRestrictionCochains.vandermonde_weight_acyclic

#check TopComb.Leray.ShatterKoszul.complementCorrection

/-- info: 'TopComb.Leray.ShatterKoszul.complementCorrection' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ShatterKoszul.complementCorrection

#check TopComb.Leray.ShatterKoszul.complementCorrection_square

/-- info: 'TopComb.Leray.ShatterKoszul.complementCorrection_square' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ShatterKoszul.complementCorrection_square

#check TopComb.Leray.ShatterKoszul.complementShear

/-- info: 'TopComb.Leray.ShatterKoszul.complementShear' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ShatterKoszul.complementShear

#check TopComb.Leray.ShatterKoszul.exists_adjustedComplement

/-- info: 'TopComb.Leray.ShatterKoszul.exists_adjustedComplement' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.ShatterKoszul.exists_adjustedComplement

#check TopComb.AlgebraicHelly.shatter_fractionalHelly_reducedModTwo_of_succ_le

/-- info: 'TopComb.AlgebraicHelly.shatter_fractionalHelly_reducedModTwo_of_succ_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatter_fractionalHelly_reducedModTwo_of_succ_le

#check TopComb.AlgebraicHelly.shatter_fractionalHelly_growth

/-- info: 'TopComb.AlgebraicHelly.shatter_fractionalHelly_growth' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatter_fractionalHelly_growth

#check TopComb.AlgebraicHelly.shatter_fractionalHelly_totalBetti

/-- info: 'TopComb.AlgebraicHelly.shatter_fractionalHelly_totalBetti' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlgebraicHelly.shatter_fractionalHelly_totalBetti
