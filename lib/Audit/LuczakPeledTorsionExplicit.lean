import TopComb.Probability.RandomGraph.TorsionExplicitGrouped
import TopComb.Probability.RandomGraph.TorsionExplicitEndpoint
import TopComb.Probability.RandomGraph.TorsionExplicitCounterexample

/-! Axiom checks for the explicit lower bound for torsion of order two in the integral homology of
random complexes of dimension two: isolated pentagons in five groups of vertices, torsion from a
pentagon whose residual is filled modulo two, and the bound for `n = 200 m` and `p = 100 / n`. -/

/-- info: 'TopComb.RandomGraph.groupedEventWeight_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.groupedEventWeight_mono

/-- info: 'TopComb.RandomGraph.grouped_finite_second_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.grouped_finite_second_moment

/-- info: 'TopComb.RandomGraph.card_grouped_common_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_grouped_common_present

/-- info: 'TopComb.RandomGraph.groupedPentagon_isolation_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.groupedPentagon_isolation_prob

/-- info: 'TopComb.RandomGraph.grouped_second_moment_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.grouped_second_moment_le

/-- info: 'TopComb.RandomGraph.grouped_absence_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.grouped_absence_lower

/-- info: 'TopComb.RandomGraph.grouped_positive_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.grouped_positive_prob

/-- info: 'TopComb.RandomGraph.grouped_p_eq_c_over_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.grouped_p_eq_c_over_n

/-- info: 'TopComb.RandomGraph.grouped_not_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.grouped_not_tendsto_zero

/-- info: 'TopComb.RandomGraph.redHom_two_torsion_of_even_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.redHom_two_torsion_of_even_boundary

/-- info: 'TopComb.RandomGraph.pentagon_kernel_zero_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagon_kernel_zero_chain

/-- info: 'TopComb.RandomGraph.pentagonResidual_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonResidual_eq

/-- info: 'TopComb.RandomGraph.pentagonResidual_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonResidual_support

/-- info: 'TopComb.RandomGraph.torsion_of_pentagon_modTwo_fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.torsion_of_pentagon_modTwo_fill

/-- info: 'TopComb.RandomGraph.pentagonIsolationProb_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonIsolationProb_eq

/-- info: 'TopComb.LinialMeshulam.outsideSpanProb_facetBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.outsideSpanProb_facetBoundary

/-- info: 'TopComb.LinialMeshulam.exterior_fillProb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinialMeshulam.exterior_fillProb

/-- info: 'TopComb.RandomGraph.grouped_good_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.grouped_good_weight

/-- info: 'TopComb.RandomGraph.grouped_exteriorGood_torsion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.grouped_exteriorGood_torsion

/-- info: 'TopComb.RandomGraph.grouped_integral_torsion_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.grouped_integral_torsion_probability

/-- info: 'TopComb.RandomGraph.luczak_peled_integral_torsion_not_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.luczak_peled_integral_torsion_not_tendsto_zero

/-- info: 'TopComb.RandomGraph.hasIntegralTwoTorsion_iff_singular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.hasIntegralTwoTorsion_iff_singular

/-- info: 'TopComb.RandomGraph.singularIntegralTwoTorsionProb_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.singularIntegralTwoTorsionProb_eq

/-- info: 'TopComb.RandomGraph.luczak_peled_singular_integral_torsion_not_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.luczak_peled_singular_integral_torsion_not_tendsto_zero

/-- info: 'TopComb.RandomGraph.grouped_singular_integral_torsion_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.grouped_singular_integral_torsion_probability

/-- info: 'TopComb.RandomGraph.luczak_peled_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.luczak_peled_counterexample
