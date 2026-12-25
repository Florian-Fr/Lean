import TopComb.PhaseRetrieval.Frames
import TopComb.PhaseRetrieval.ComplexGenericVectors

/-! # Axiom audit of the library: signal reconstruction without phase

Prints the main results and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/PhaseRetrievalFrames.lean`.

From R. Balan, P. Casazza and D. Edidin, *On signal reconstruction without phase*, Appl. Comput.
Harmon. Anal. 20 (2006), 345–356, arXiv:math/0412411. -/

#check TopComb.PhaseRetrieval.RetrievesPhase.complement_property

/-- info: 'TopComb.PhaseRetrieval.RetrievesPhase.complement_property' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.RetrievesPhase.complement_property

#check TopComb.PhaseRetrieval.retrievesPhase_real_iff_complement_property

/-- info: 'TopComb.PhaseRetrieval.retrievesPhase_real_iff_complement_property' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.retrievesPhase_real_iff_complement_property

#check TopComb.PhaseRetrieval.RetrievesPhase.two_mul_finrank_sub_one_le_card

/-- info: 'TopComb.PhaseRetrieval.RetrievesPhase.two_mul_finrank_sub_one_le_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.RetrievesPhase.two_mul_finrank_sub_one_le_card

#check TopComb.PhaseRetrieval.RetrievesPhase.two_mul_finrank_le_card_complex

/-- info: 'TopComb.PhaseRetrieval.RetrievesPhase.two_mul_finrank_le_card_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.RetrievesPhase.two_mul_finrank_le_card_complex

#check TopComb.PhaseRetrieval.retrievesPhase_iff_doesPR

/-- info: 'TopComb.PhaseRetrieval.retrievesPhase_iff_doesPR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.retrievesPhase_iff_doesPR

#check TopComb.PhaseRetrieval.exists_retrievesPhase_not_linearIndependent

/-- info: 'TopComb.PhaseRetrieval.exists_retrievesPhase_not_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.exists_retrievesPhase_not_linearIndependent

#check TopComb.PhaseRetrieval.exists_open_dense_generic_reconstruction

/-- info: 'TopComb.PhaseRetrieval.exists_open_dense_generic_reconstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.exists_open_dense_generic_reconstruction

#check TopComb.PhaseRetrieval.isOpen_retrievesPhase_complex

/-- info: 'TopComb.PhaseRetrieval.isOpen_retrievesPhase_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.isOpen_retrievesPhase_complex

#check TopComb.PhaseRetrieval.dense_retrievesPhase_complex

/-- info: 'TopComb.PhaseRetrieval.dense_retrievesPhase_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.dense_retrievesPhase_complex

#check TopComb.PhaseRetrieval.isOpen_dense_retrievesPhase_complex

/-- info: 'TopComb.PhaseRetrieval.isOpen_dense_retrievesPhase_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.isOpen_dense_retrievesPhase_complex

#check TopComb.PhaseRetrieval.ae_exists_open_dense_reconstruction_complex

/-- info: 'TopComb.PhaseRetrieval.ae_exists_open_dense_reconstruction_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.ae_exists_open_dense_reconstruction_complex
