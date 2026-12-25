import TopComb.PhaseRetrieval.Subspaces
import TopComb.PhaseRetrieval.HyperplaneExamples

/-! # Axiom audit: phase retrieval by hyperplanes

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/PhaseRetrievalHyperplanes.lean`.

Source: S. Botelho-Andrade, P. G. Casazza, D. Cheng, J. Haas and T. T. Tran, *Phase retrieval by
hyperplanes*, arXiv:1703.02678. -/

#check TopComb.PhaseRetrieval.subspacesDoPR_iff_span
#check TopComb.PhaseRetrieval.linesDoPR_iff_complement
#check TopComb.PhaseRetrieval.le_card_of_linesDoPR
#check TopComb.PhaseRetrieval.subspacesDoPR_orthogonal_iff
#check TopComb.PhaseRetrieval.tight_iff_sum_starProjection
#check TopComb.PhaseRetrieval.sum_starProjection_orthogonal
#check TopComb.PhaseRetrieval.doNR_and_orthogonal_doNR
#check TopComb.PhaseRetrieval.subspacesDoPR_iff_orthogonal_of_tight
#check TopComb.PhaseRetrieval.linesDoPR_iff_hyperplanes_of_scalable
#check TopComb.PhaseRetrieval.le_card_of_hyperplanesDoPR
#check TopComb.PhaseRetrieval.linearIndependent_of_hyperplanesDoPR
#check TopComb.PhaseRetrieval.exists_linesDoPR_not_hyperplanesDoNR
#check TopComb.PhaseRetrieval.exists_hyperplanesDoPR_not_linesDoPR_three
#check TopComb.PhaseRetrieval.exists_hyperplanesDoPR_four

/-- info: 'TopComb.PhaseRetrieval.subspacesDoPR_iff_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PhaseRetrieval.subspacesDoPR_iff_span

/-- info: 'TopComb.PhaseRetrieval.linesDoPR_iff_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PhaseRetrieval.linesDoPR_iff_complement

/-- info: 'TopComb.PhaseRetrieval.le_card_of_linesDoPR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PhaseRetrieval.le_card_of_linesDoPR

/-- info: 'TopComb.PhaseRetrieval.subspacesDoPR_orthogonal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PhaseRetrieval.subspacesDoPR_orthogonal_iff

/-- info: 'TopComb.PhaseRetrieval.tight_iff_sum_starProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PhaseRetrieval.tight_iff_sum_starProjection

/-- info: 'TopComb.PhaseRetrieval.sum_starProjection_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PhaseRetrieval.sum_starProjection_orthogonal

/-- info: 'TopComb.PhaseRetrieval.doNR_and_orthogonal_doNR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PhaseRetrieval.doNR_and_orthogonal_doNR

/-- info: 'TopComb.PhaseRetrieval.subspacesDoPR_iff_orthogonal_of_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PhaseRetrieval.subspacesDoPR_iff_orthogonal_of_tight

/-- info: 'TopComb.PhaseRetrieval.linesDoPR_iff_hyperplanes_of_scalable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PhaseRetrieval.linesDoPR_iff_hyperplanes_of_scalable

/-- info: 'TopComb.PhaseRetrieval.le_card_of_hyperplanesDoPR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PhaseRetrieval.le_card_of_hyperplanesDoPR

/-- info: 'TopComb.PhaseRetrieval.linearIndependent_of_hyperplanesDoPR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PhaseRetrieval.linearIndependent_of_hyperplanesDoPR

/-- info: 'TopComb.PhaseRetrieval.exists_linesDoPR_not_hyperplanesDoNR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PhaseRetrieval.exists_linesDoPR_not_hyperplanesDoNR

/-- info: 'TopComb.PhaseRetrieval.exists_hyperplanesDoPR_not_linesDoPR_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PhaseRetrieval.exists_hyperplanesDoPR_not_linesDoPR_three

/-- info: 'TopComb.PhaseRetrieval.exists_hyperplanesDoPR_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PhaseRetrieval.exists_hyperplanesDoPR_four
