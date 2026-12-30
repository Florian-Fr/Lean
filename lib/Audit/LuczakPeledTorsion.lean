import TopComb.Probability.RandomGraph.PentagonPattern
import TopComb.Probability.RandomGraph.TorsionPivotal
import TopComb.Probability.RandomGraph.TorsionPatternProbability
import TopComb.Probability.RandomGraph.TorsionHarris
import TopComb.Probability.RandomGraph.TorsionPatternRank
import TopComb.Probability.RandomGraph.TorsionExteriorCone
import TopComb.Probability.RandomGraph.TorsionPentagonProbability
import TopComb.Probability.RandomGraph.TorsionPentagonSigns
import TopComb.Probability.RandomGraph.TorsionPentagonParity
import TopComb.Probability.RandomGraph.TorsionPentagonRational

/-! Exact standard-axiom guards for the verified proof components of the
Łuczak–Peled torsion counterexample. No end-to-end asymptotic claim. -/

/-- info: 'TopComb.RandomGraph.pentagonPair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonPair

/-- info: 'TopComb.RandomGraph.pentagonTriple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonTriple

/-- info: 'TopComb.RandomGraph.pentagonQuad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonQuad

/-- info: 'TopComb.RandomGraph.card_pentagonPair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_pentagonPair

/-- info: 'TopComb.RandomGraph.card_pentagonTriple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_pentagonTriple

/-- info: 'TopComb.RandomGraph.card_pentagonQuad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_pentagonQuad

/-- info: 'TopComb.RandomGraph.pentagonPair_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonPair_injective

/-- info: 'TopComb.RandomGraph.pentagonTriple_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonTriple_injective

/-- info: 'TopComb.RandomGraph.pentagonPair_subset_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonPair_subset_triple

/-- info: 'TopComb.RandomGraph.pentagon_adjacent_pair_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagon_adjacent_pair_union

/-- info: 'TopComb.RandomGraph.card_pentagon_nonadjacent_pair_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_pentagon_nonadjacent_pair_union

/-- info: 'TopComb.RandomGraph.pentagonJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonJoin

/-- info: 'TopComb.RandomGraph.pentagonRidge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonRidge

/-- info: 'TopComb.RandomGraph.pentagonFacet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonFacet

/-- info: 'TopComb.RandomGraph.pentagonJoin_subset_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonJoin_subset_iff

/-- info: 'TopComb.RandomGraph.card_pentagonJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_pentagonJoin

/-- info: 'TopComb.RandomGraph.pentagonJoin_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonJoin_union

/-- info: 'TopComb.RandomGraph.card_pentagonRidge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_pentagonRidge

/-- info: 'TopComb.RandomGraph.card_pentagonFacet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_pentagonFacet

/-- info: 'TopComb.RandomGraph.pentagonRidge_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonRidge_injective

/-- info: 'TopComb.RandomGraph.pentagonFacet_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonFacet_injective

/-- info: 'TopComb.RandomGraph.pentagonRidge_subset_facet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonRidge_subset_facet_iff

/-- info: 'TopComb.RandomGraph.pentagon_adjacent_ridge_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagon_adjacent_ridge_union

/-- info: 'TopComb.RandomGraph.pentagon_common_adjacent_coface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagon_common_adjacent_coface

/-- info: 'TopComb.RandomGraph.pentagon_no_common_nonadjacent_coface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagon_no_common_nonadjacent_coface

/-- info: 'TopComb.RandomGraph.card_pentagon_ridge_biUnion_le_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_pentagon_ridge_biUnion_le_lower

/-- info: 'TopComb.RandomGraph.card_pentagon_facet_biUnion_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_pentagon_facet_biUnion_lower

/-- info: 'TopComb.RandomGraph.card_pentagon_facet_biUnion_le_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_pentagon_facet_biUnion_le_lower

/-- info: 'TopComb.RandomGraph.pentagonForbiddenAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonForbiddenAt

/-- info: 'TopComb.RandomGraph.pentagonForbidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonForbidden

/-- info: 'TopComb.RandomGraph.mem_pentagonForbidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_pentagonForbidden

/-- info: 'TopComb.RandomGraph.pentagonFacet_insert_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonFacet_insert_next

/-- info: 'TopComb.RandomGraph.pentagonFacet_insert_prev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonFacet_insert_prev

/-- info: 'TopComb.RandomGraph.pentagonForbiddenAt_eq_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonForbiddenAt_eq_image

/-- info: 'TopComb.RandomGraph.card_pentagonForbiddenAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_pentagonForbiddenAt

/-- info: 'TopComb.RandomGraph.pentagonForbiddenAt_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonForbiddenAt_disjoint

/-- info: 'TopComb.RandomGraph.card_pentagonForbidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_pentagonForbidden

/-- info: 'TopComb.RandomGraph.bernoulliSubsetWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bernoulliSubsetWeight

/-- info: 'TopComb.RandomGraph.bernoulliSubsetWeight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bernoulliSubsetWeight_nonneg

/-- info: 'TopComb.RandomGraph.sum_bernoulliSubsetWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.sum_bernoulliSubsetWeight

/-- info: 'TopComb.RandomGraph.bernoulliSubsetWeight_insert_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bernoulliSubsetWeight_insert_relation

/-- info: 'TopComb.RandomGraph.columnSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.columnSpan

/-- info: 'TopComb.RandomGraph.mem_columnSpan_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_columnSpan_of_mem

/-- info: 'TopComb.RandomGraph.essentialColumns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.essentialColumns

/-- info: 'TopComb.RandomGraph.essentialColumns_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.essentialColumns_independent

/-- info: 'TopComb.RandomGraph.card_essentialColumns_le_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_essentialColumns_le_rank

/-- info: 'TopComb.RandomGraph.outsideSpanProb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.outsideSpanProb

/-- info: 'TopComb.RandomGraph.essentialColumnProb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.essentialColumnProb

/-- info: 'TopComb.RandomGraph.essentialColumnProb_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.essentialColumnProb_nonneg

/-- info: 'TopComb.RandomGraph.outsideSpanProb_mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.outsideSpanProb_mul_eq

/-- info: 'TopComb.RandomGraph.sum_essentialColumnProb_le_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.sum_essentialColumnProb_le_rank

/-- info: 'TopComb.RandomGraph.mul_sum_outsideSpanProb_le_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mul_sum_outsideSpanProb_le_rank

/-- info: 'TopComb.RandomGraph.outsideSpanProb_eq_of_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.outsideSpanProb_eq_of_perm

/-- info: 'TopComb.RandomGraph.outsideSpanProb_eq_of_linearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.outsideSpanProb_eq_of_linearEquiv

/-- info: 'TopComb.RandomGraph.outsideSpanProb_le_rank_div_of_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.outsideSpanProb_le_rank_div_of_equal

/-- info: 'TopComb.RandomGraph.outsideSpanProb_le_rank_div_of_transitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.outsideSpanProb_le_rank_div_of_transitive

/-- info: 'TopComb.RandomGraph.localBernoulliWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.localBernoulliWeight

/-- info: 'TopComb.RandomGraph.sum_localBernoulliWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.sum_localBernoulliWeight

/-- info: 'TopComb.RandomGraph.prescribedPatternSamples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.prescribedPatternSamples

/-- info: 'TopComb.RandomGraph.prescribedPatternProb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.prescribedPatternProb

/-- info: 'TopComb.RandomGraph.prescribedPatternProb_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.prescribedPatternProb_eq

/-- info: 'TopComb.RandomGraph.prescribedPatternProb_union_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.prescribedPatternProb_union_eq_mul

/-- info: 'TopComb.RandomGraph.prescribedReadProb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.prescribedReadProb

/-- info: 'TopComb.RandomGraph.prescribedReadProb_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.prescribedReadProb_partition

/-- info: 'TopComb.RandomGraph.prescribedReadProb_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.prescribedReadProb_eq_mul

/-- info: 'TopComb.RandomGraph.weighted_second_moment_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.weighted_second_moment_nonzero

/-- info: 'TopComb.RandomGraph.weighted_positive_prob_ge_second_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.weighted_positive_prob_ge_second_moment

/-- info: 'TopComb.RandomGraph.bernoulliEventProb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bernoulliEventProb

/-- info: 'TopComb.RandomGraph.BernoulliIncreasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BernoulliIncreasing

/-- info: 'TopComb.RandomGraph.bernoulliSubsetWeight_logmodular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bernoulliSubsetWeight_logmodular

/-- info: 'TopComb.RandomGraph.bernoulliEventProb_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bernoulliEventProb_nonneg

/-- info: 'TopComb.RandomGraph.bernoulliEventProb_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bernoulliEventProb_univ

/-- info: 'TopComb.RandomGraph.bernoulliEventProb_inter_ge_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bernoulliEventProb_inter_ge_mul

/-- info: 'TopComb.RandomGraph.bernoulliEventsInter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bernoulliEventsInter

/-- info: 'TopComb.RandomGraph.bernoulliEventsInter_increasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bernoulliEventsInter_increasing

/-- info: 'TopComb.RandomGraph.bernoulliEventProb_eventsInter_ge_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bernoulliEventProb_eventsInter_ge_prod

/-- info: 'TopComb.RandomGraph.prescribedReadProb_empty_eq_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.prescribedReadProb_empty_eq_event

/-- info: 'TopComb.RandomGraph.prescribedReadProb_eventsInter_ge_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.prescribedReadProb_eventsInter_ge_prod

/-- info: 'TopComb.RandomGraph.pentagon_sum_kernel_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagon_sum_kernel_zero

/-- info: 'TopComb.RandomGraph.signed_pentagon_projection_kernel_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.signed_pentagon_projection_kernel_zero

/-- info: 'TopComb.RandomGraph.exists_half_boundary_not_in_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exists_half_boundary_not_in_range

/-- info: 'TopComb.RandomGraph.exists_two_torsion_cokernel_of_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exists_two_torsion_cokernel_of_projection

/-- info: 'TopComb.RandomGraph.lift_modTwo_matrix_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.lift_modTwo_matrix_cycle

/-- info: 'TopComb.RandomGraph.signed_pentagon_matrix_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.signed_pentagon_matrix_projection

/-- info: 'TopComb.RandomGraph.exists_two_torsion_cokernel_of_pentagon_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exists_two_torsion_cokernel_of_pentagon_matrix

/-- info: 'TopComb.RandomGraph.exists_two_torsion_homology_of_half_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exists_two_torsion_homology_of_half_boundary

/-- info: 'TopComb.RandomGraph.exists_two_torsion_homology_of_pentagon_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exists_two_torsion_homology_of_pentagon_matrix

/-- info: 'TopComb.RandomGraph.clear_matrix_denominators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.clear_matrix_denominators

/-- info: 'TopComb.RandomGraph.exists_order_two_of_even_annihilators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exists_order_two_of_even_annihilators

/-- info: 'TopComb.RandomGraph.modTwoRowEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.modTwoRowEval

/-- info: 'TopComb.RandomGraph.modTwoRowEval_mulVec_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.modTwoRowEval_mulVec_eq_zero

/-- info: 'TopComb.RandomGraph.exists_two_torsion_homology_of_rational_fill_detected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exists_two_torsion_homology_of_rational_fill_detected

/-- info: 'TopComb.RandomGraph.exists_two_torsion_homology_of_rational_fill_row_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exists_two_torsion_homology_of_rational_fill_row_parity

/-- info: 'TopComb.RandomGraph.exists_exterior_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exists_exterior_cone

/-- info: 'TopComb.RandomGraph.exists_clean_induced_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exists_clean_induced_vertices

/-- info: 'TopComb.RandomGraph.exists_exterior_cone_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exists_exterior_cone_clean

/-- info: 'TopComb.RandomGraph.PossibleDFace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.PossibleDFace

/-- info: 'TopComb.RandomGraph.liftDFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.liftDFaces

/-- info: 'TopComb.RandomGraph.card_liftDFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_liftDFaces

/-- info: 'TopComb.RandomGraph.mem_liftDFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_liftDFaces

/-- info: 'TopComb.RandomGraph.pentagonPresent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonPresent

/-- info: 'TopComb.RandomGraph.mem_pentagonPresent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_pentagonPresent

/-- info: 'TopComb.RandomGraph.card_pentagonPresent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_pentagonPresent

/-- info: 'TopComb.RandomGraph.pentagonPresent_disjoint_forbidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonPresent_disjoint_forbidden

/-- info: 'TopComb.RandomGraph.pentagonPresentDFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonPresentDFaces

/-- info: 'TopComb.RandomGraph.pentagonForbiddenDFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonForbiddenDFaces

/-- info: 'TopComb.RandomGraph.pentagonDFaces_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonDFaces_disjoint

/-- info: 'TopComb.RandomGraph.pentagonIsolationProb_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonIsolationProb_eq

/-- info: 'TopComb.RandomGraph.inducedDFaceCoords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.inducedDFaceCoords

/-- info: 'TopComb.RandomGraph.pentagon_induced_coords_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagon_induced_coords_disjoint

/-- info: 'TopComb.RandomGraph.pentagon_induced_readProb_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagon_induced_readProb_eq_mul

/-- info: 'TopComb.RandomGraph.bd_oriented_append_triple_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bd_oriented_append_triple_eval

/-- info: 'TopComb.RandomGraph.pentagonRidgeList' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonRidgeList

/-- info: 'TopComb.RandomGraph.pentagonFacetList' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonFacetList

/-- info: 'TopComb.RandomGraph.pentagonRidgeList_toFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonRidgeList_toFinset

/-- info: 'TopComb.RandomGraph.pentagonFacetList_toFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonFacetList_toFinset

/-- info: 'TopComb.RandomGraph.pentagonRidgeList_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonRidgeList_nodup

/-- info: 'TopComb.RandomGraph.pentagonFacetList_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonFacetList_nodup

/-- info: 'TopComb.RandomGraph.pentagonRidgeSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonRidgeSign

/-- info: 'TopComb.RandomGraph.pentagonRidgeSign_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonRidgeSign_sq

/-- info: 'TopComb.RandomGraph.pentagon_oriented_boundary_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagon_oriented_boundary_entry

/-- info: 'TopComb.RandomGraph.pentagon_oriented_row_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagon_oriented_row_projection

/-- info: 'TopComb.RandomGraph.bd_oriented_eval_zero_of_not_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bd_oriented_eval_zero_of_not_subset

/-- info: 'TopComb.RandomGraph.pentagon_reoriented_row_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagon_reoriented_row_projection

/-- info: 'TopComb.RandomGraph.int_bdFace_modTwo_indicator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.int_bdFace_modTwo_indicator

/-- info: 'TopComb.RandomGraph.pentagonParity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonParity

/-- info: 'TopComb.RandomGraph.pentagonParity_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonParity_add

/-- info: 'TopComb.RandomGraph.pentagonParity_bdFace_facet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonParity_bdFace_facet

/-- info: 'TopComb.RandomGraph.pentagonParity_bdFace_avoids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonParity_bdFace_avoids

/-- info: 'TopComb.RandomGraph.pentagonRidge_subset_exterior_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonRidge_subset_exterior_iff

/-- info: 'TopComb.RandomGraph.pentagonParity_bdFace_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonParity_bdFace_exterior

/-- info: 'TopComb.RandomGraph.pentagonRationalSolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonRationalSolve

/-- info: 'TopComb.RandomGraph.pentagonRationalSolve_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pentagonRationalSolve_eq

/-- info: 'TopComb.RandomGraph.exists_pentagon_projection_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exists_pentagon_projection_match
