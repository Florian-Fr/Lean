module

import TopComb.PhaseRetrieval.Numbers
import TopComb.PhaseRetrieval.General
import TopComb.PhaseRetrieval.GenericTopology

/-! # Axiom audit of the library: real quadratic phase retrieval

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/PhaseRetrieval.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

From the formalization of arXiv:2609.26723 (`papers/2609.26723`), Proposition 2.1, equation (2),
the numbers `p₊(r)` and `ρ(m)`, and the bound `p₊(r) ≤ 2r − 1` of Balan, Casazza and Edidin
behind the odd upper bound of Corollary 5.1; and Balan–Casazza–Edidin, Theorem 2.2 and
Corollaries 2.6 and 2.7(1), as cited in the proof of Corollary 5.1: full-spark families, their
open dense locus, and phase retrieval at and above the count `2r − 1`. -/

#check TopComb.PhaseRetrieval.doesPR_iff_nonsingular
/-- info: 'TopComb.PhaseRetrieval.doesPR_iff_nonsingular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.doesPR_iff_nonsingular

#check TopComb.PhaseRetrieval.nonsingular_iff_span
/-- info: 'TopComb.PhaseRetrieval.nonsingular_iff_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.nonsingular_iff_span

#check TopComb.PhaseRetrieval.prpsd_iff_exists_posDef
/-- info: 'TopComb.PhaseRetrieval.prpsd_iff_exists_posDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.prpsd_iff_exists_posDef

#check TopComb.PhaseRetrieval.DoesPR.sum_posDef
/-- info: 'TopComb.PhaseRetrieval.DoesPR.sum_posDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.DoesPR.sum_posDef

#check TopComb.PhaseRetrieval.add_sum_reconstruction
/-- info: 'TopComb.PhaseRetrieval.add_sum_reconstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.add_sum_reconstruction

#check TopComb.PhaseRetrieval.DoesPR.exists_posDef
/-- info: 'TopComb.PhaseRetrieval.DoesPR.exists_posDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.DoesPR.exists_posDef

#check TopComb.PhaseRetrieval.PRPSD.mono_measurements
/-- info: 'TopComb.PhaseRetrieval.PRPSD.mono_measurements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.PRPSD.mono_measurements

#check TopComb.PhaseRetrieval.PRPSD.mono_dimension
/-- info: 'TopComb.PhaseRetrieval.PRPSD.mono_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.PRPSD.mono_dimension

#check TopComb.PhaseRetrieval.PRPSD.dimension_le
/-- info: 'TopComb.PhaseRetrieval.PRPSD.dimension_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.PRPSD.dimension_le

#check TopComb.PhaseRetrieval.exists_prpsd
/-- info: 'TopComb.PhaseRetrieval.exists_prpsd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.exists_prpsd

#check TopComb.PhaseRetrieval.pPlus_isLeast
/-- info: 'TopComb.PhaseRetrieval.pPlus_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.pPlus_isLeast

#check TopComb.PhaseRetrieval.pPlus_posDef_isLeast
/-- info: 'TopComb.PhaseRetrieval.pPlus_posDef_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.pPlus_posDef_isLeast

#check TopComb.PhaseRetrieval.rho_isGreatest
/-- info: 'TopComb.PhaseRetrieval.rho_isGreatest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.rho_isGreatest

#check TopComb.PhaseRetrieval.prpsd_iff_le_rho
/-- info: 'TopComb.PhaseRetrieval.prpsd_iff_le_rho' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.prpsd_iff_le_rho

#check TopComb.PhaseRetrieval.eq_zero_of_dotProduct_momentVector
/-- info: 'TopComb.PhaseRetrieval.eq_zero_of_dotProduct_momentVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.eq_zero_of_dotProduct_momentVector

#check TopComb.PhaseRetrieval.nonsingular_momentVector
/-- info: 'TopComb.PhaseRetrieval.nonsingular_momentVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.nonsingular_momentVector

#check TopComb.PhaseRetrieval.prpsd_two_mul_sub_one
/-- info: 'TopComb.PhaseRetrieval.prpsd_two_mul_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.prpsd_two_mul_sub_one

#check TopComb.PhaseRetrieval.pPlus_le_two_mul_sub_one
/-- info: 'TopComb.PhaseRetrieval.pPlus_le_two_mul_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.pPlus_le_two_mul_sub_one

#check TopComb.PhaseRetrieval.FullSpark

#check TopComb.PhaseRetrieval.FullSpark.mulVec_injective
/--
info: 'TopComb.PhaseRetrieval.FullSpark.mulVec_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.FullSpark.mulVec_injective

#check TopComb.PhaseRetrieval.FullSpark.eq_zero_of_card_le
/--
info: 'TopComb.PhaseRetrieval.FullSpark.eq_zero_of_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.FullSpark.eq_zero_of_card_le

#check TopComb.PhaseRetrieval.FullSpark.nonsingular
/--
info: 'TopComb.PhaseRetrieval.FullSpark.nonsingular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.FullSpark.nonsingular

#check TopComb.PhaseRetrieval.FullSpark.doesPR
/--
info: 'TopComb.PhaseRetrieval.FullSpark.doesPR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.FullSpark.doesPR

#check TopComb.PhaseRetrieval.DoesPR.fullSpark
/--
info: 'TopComb.PhaseRetrieval.DoesPR.fullSpark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.DoesPR.fullSpark

#check TopComb.PhaseRetrieval.doesPR_rankOne_iff_fullSpark
/--
info: 'TopComb.PhaseRetrieval.doesPR_rankOne_iff_fullSpark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.doesPR_rankOne_iff_fullSpark

#check TopComb.PhaseRetrieval.isOpen_fullSpark
/--
info: 'TopComb.PhaseRetrieval.isOpen_fullSpark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.isOpen_fullSpark

#check TopComb.PhaseRetrieval.dense_fullSpark
/--
info: 'TopComb.PhaseRetrieval.dense_fullSpark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.dense_fullSpark

#check TopComb.PhaseRetrieval.isOpen_dense_fullSpark
/--
info: 'TopComb.PhaseRetrieval.isOpen_dense_fullSpark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.isOpen_dense_fullSpark

#check TopComb.PhaseRetrieval.dense_doesPR_rankOne
/--
info: 'TopComb.PhaseRetrieval.dense_doesPR_rankOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.dense_doesPR_rankOne

#check TopComb.PhaseRetrieval.exists_open_dense_doesPR_rankOne
/--
info: 'TopComb.PhaseRetrieval.exists_open_dense_doesPR_rankOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.exists_open_dense_doesPR_rankOne

#check TopComb.PhaseRetrieval.isOpen_doesPR_rankOne
/--
info: 'TopComb.PhaseRetrieval.isOpen_doesPR_rankOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.isOpen_doesPR_rankOne

#check TopComb.PhaseRetrieval.isOpen_dense_doesPR_rankOne
/--
info: 'TopComb.PhaseRetrieval.isOpen_dense_doesPR_rankOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhaseRetrieval.isOpen_dense_doesPR_rankOne
