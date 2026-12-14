module

-- A `module`, so that only the public part of each imported module is mapped: as a plain file,
-- with the library's LML development in its import closure, it exceeds the default memory-map
-- limit (`vm.max_map_count` 65530). `#print axioms` still sees every proof.

import AdmissiblePrescribable

/-! # Axiom audit

Prints the final statements and checks that every one of them, and the main intermediate results,
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit.lean`.

To read the statements one needs the definitions in `AdmissiblePrescribable/Statement.lean` and,
in the library (`../../lib`, namespace `TopComb`), `TopComb/Basic/Defs.lean` and
`TopComb/Prescribable/Defs.lean`; the chessboard complex `sigmaCx`
(`TopComb/Spaces/Chessboard.lean`, Theorem 8.4); the paper's Bousfield–Kan model `HocolimG` of
`hocolim(G)` with its action `bkAct` (`Spaces/BKModel.lean`, the `_bk` form of Theorem 1.3); the
input statements in `TopComb/Prescribable/Inputs.lean` and `TopComb/PL/Inputs.lean` (all proved;
`MWPosInput` by the library's `TopComb.mwPosInput`, `MWInput` is the statement of [paper, Thm. 4.3,
⇐]); and, for
the codimension-2 results, the definitions in `TopComb/PL/` (cells, `twist`, `cobdry`, `IsGP`,
`IsStrongGP`, `localSign`, `phi`) and the statements `FingerMove`, `GlobalDisjunction`
(`TopComb/PL/Moves.lean`) and `GlobalDisjunctionStmt` (`TopComb/PLTop/Disjunction.lean`) of
Lemma 5.1 and Theorem 6.1.

After the final results come the main intermediate results. Some intermediate forms take inputs
as hypotheses that are proved elsewhere in the project; the comments say so. The guards of the
library's results (the literature results, the PL topology of Lemma 5.1 and Theorem 6.1, …) are
in the library's `Audit.lean`. -/

-- The final results (`Results/Final.lean`, and `MWPos/LMLFinal.lean` for the general
-- codimension-3 forms and `mwInput`), one per result of the paper, all unconditional.
-- `Results/Final.lean` cannot import the library's proof of `MWPosInput` (memory-map limit), so
-- it states those forms with the hypothesis `MWPosInput r d` (`*_of_mwPosInput`);
-- `MWPos/LMLFinal.lean` discharges it.
#check AdmissiblePrescribable.Final.theorem_6_1
#check AdmissiblePrescribable.Final.theorem_6_1_stmt
#check AdmissiblePrescribable.Final.lemma_5_1
#check AdmissiblePrescribable.Final.corollary_5_2
#check AdmissiblePrescribable.Final.mwInput
#check AdmissiblePrescribable.Final.mwInput_of_mwPosInput
#check AdmissiblePrescribable.Final.theorem_1_3
#check AdmissiblePrescribable.Final.theorem_1_3_bk
#check AdmissiblePrescribable.Final.theorem_1_5
#check AdmissiblePrescribable.Final.theorem_C
#check AdmissiblePrescribable.Final.theorem_4_1
#check AdmissiblePrescribable.Final.theorem_4_2
#check AdmissiblePrescribable.Final.theorem_4_3
#check AdmissiblePrescribable.Final.theorem_4_3_of_mwPosInput
#check AdmissiblePrescribable.Final.theorem_4_3_eq
#check AdmissiblePrescribable.Final.theorem_4_3_onlyIf
#check AdmissiblePrescribable.Final.theorem_1_6_a
#check AdmissiblePrescribable.Final.theorem_1_6_a_of_mwPosInput
#check AdmissiblePrescribable.Final.theorem_1_6_a_eq
#check AdmissiblePrescribable.Final.theorem_7_1
#check AdmissiblePrescribable.Final.theorem_1_6_b
#check AdmissiblePrescribable.Final.theorem_7_2
#check AdmissiblePrescribable.Final.theorem_7_2_of_not_isPrimePow
#check AdmissiblePrescribable.Final.theorem_1_2_i
#check AdmissiblePrescribable.Final.theorem_1_2_ii_a_dhat
#check AdmissiblePrescribable.Final.theorem_1_2_ii_a
#check AdmissiblePrescribable.Final.theorem_1_2_ii_a_of_mwPosInput
#check AdmissiblePrescribable.Final.theorem_1_2_ii_a_eq
#check AdmissiblePrescribable.Final.theorem_1_2_ii_b
#check AdmissiblePrescribable.Final.theorem_1_4_a_dhat
#check AdmissiblePrescribable.Final.theorem_1_4_a
#check AdmissiblePrescribable.Final.theorem_1_4_a_of_mwPosInput
#check AdmissiblePrescribable.Final.theorem_1_4_a_eq
#check AdmissiblePrescribable.Final.theorem_1_4_b
#check AdmissiblePrescribable.Final.not_topAPConjecture_3_8
#check AdmissiblePrescribable.Final.not_topAPConjecture_3_20
#check AdmissiblePrescribable.Final.not_topAPConjecture_6_18
#check AdmissiblePrescribable.Final.counterexample_3_8
#check AdmissiblePrescribable.Final.counterexample_3_20
#check AdmissiblePrescribable.Final.counterexample_6_18
#check AdmissiblePrescribable.Final.theorem_8_1
#check AdmissiblePrescribable.Final.lemma_8_2
#check AdmissiblePrescribable.Final.corollary_8_3
#check AdmissiblePrescribable.Final.theorem_8_4
#check AdmissiblePrescribable.Final.theorem_8_4_unbalanced
#check AdmissiblePrescribable.Final.theorem_9_2
#check AdmissiblePrescribable.Final.theorem_9_2_admissible
#check AdmissiblePrescribable.Final.theorem_1_8
#check AdmissiblePrescribable.Final.theorem_9_4
#check AdmissiblePrescribable.Final.theorem_9_5
#check AdmissiblePrescribable.Final.theorem_9_7
#check AdmissiblePrescribable.Final.theorem_9_8
#check AdmissiblePrescribable.Final.theorem_9_1
#check AdmissiblePrescribable.Final.problem_9_3_of_balanced
#check AdmissiblePrescribable.Final.problem_9_3_iff_of_balanced
#check AdmissiblePrescribable.Final.problem_9_3_two
#check AdmissiblePrescribable.Final.problem_9_3_optimal
#check AdmissiblePrescribable.Final.problem_9_3_balanced_optimal
#check AdmissiblePrescribable.Final.theorem_9_7_elementaryAbelian
#check AdmissiblePrescribable.Final.theorem_9_7_cycleJoin
#check AdmissiblePrescribable.Final.theorem_9_8_basuGhosh
#print AdmissiblePrescribable.Problem_9_3

/-- info: 'AdmissiblePrescribable.Final.theorem_6_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_6_1

/-- info: 'AdmissiblePrescribable.Final.theorem_6_1_stmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_6_1_stmt

/-- info: 'AdmissiblePrescribable.Final.lemma_5_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.lemma_5_1

/-- info: 'AdmissiblePrescribable.Final.corollary_5_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.corollary_5_2

/-- info: 'AdmissiblePrescribable.Final.mwInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.mwInput

/-- info: 'AdmissiblePrescribable.Final.mwInput_of_mwPosInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.mwInput_of_mwPosInput

/-- info: 'AdmissiblePrescribable.Final.theorem_1_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_1_3

/-- info: 'AdmissiblePrescribable.Final.theorem_1_3_bk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_1_3_bk

/-- info: 'AdmissiblePrescribable.Final.theorem_1_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_1_5

/-- info: 'AdmissiblePrescribable.Final.theorem_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_C

/-- info: 'AdmissiblePrescribable.Final.theorem_4_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_4_1

/-- info: 'AdmissiblePrescribable.Final.theorem_4_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_4_2

/-- info: 'AdmissiblePrescribable.Final.theorem_4_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_4_3

/-- info: 'AdmissiblePrescribable.Final.theorem_4_3_of_mwPosInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_4_3_of_mwPosInput

/-- info: 'AdmissiblePrescribable.Final.theorem_4_3_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_4_3_eq

/-- info: 'AdmissiblePrescribable.Final.theorem_4_3_onlyIf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_4_3_onlyIf

/-- info: 'AdmissiblePrescribable.Final.theorem_1_6_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_1_6_a

/-- info: 'AdmissiblePrescribable.Final.theorem_1_6_a_of_mwPosInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_1_6_a_of_mwPosInput

/-- info: 'AdmissiblePrescribable.Final.theorem_1_6_a_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_1_6_a_eq

/-- info: 'AdmissiblePrescribable.Final.theorem_7_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_7_1

/-- info: 'AdmissiblePrescribable.Final.theorem_1_6_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_1_6_b

/-- info: 'AdmissiblePrescribable.Final.theorem_7_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_7_2

/-- info: 'AdmissiblePrescribable.Final.theorem_7_2_of_not_isPrimePow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_7_2_of_not_isPrimePow

/-- info: 'AdmissiblePrescribable.Final.theorem_1_2_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_1_2_i

/-- info: 'AdmissiblePrescribable.Final.theorem_1_2_ii_a_dhat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_1_2_ii_a_dhat

/-- info: 'AdmissiblePrescribable.Final.theorem_1_2_ii_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_1_2_ii_a

/-- info: 'AdmissiblePrescribable.Final.theorem_1_2_ii_a_of_mwPosInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_1_2_ii_a_of_mwPosInput

/-- info: 'AdmissiblePrescribable.Final.theorem_1_2_ii_a_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_1_2_ii_a_eq

/-- info: 'AdmissiblePrescribable.Final.theorem_1_2_ii_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_1_2_ii_b

/-- info: 'AdmissiblePrescribable.Final.theorem_1_4_a_dhat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_1_4_a_dhat

/-- info: 'AdmissiblePrescribable.Final.theorem_1_4_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_1_4_a

/-- info: 'AdmissiblePrescribable.Final.theorem_1_4_a_of_mwPosInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_1_4_a_of_mwPosInput

/-- info: 'AdmissiblePrescribable.Final.theorem_1_4_a_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_1_4_a_eq

/-- info: 'AdmissiblePrescribable.Final.theorem_1_4_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_1_4_b

/-- info: 'AdmissiblePrescribable.Final.not_topAPConjecture_3_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.not_topAPConjecture_3_8

/-- info: 'AdmissiblePrescribable.Final.not_topAPConjecture_3_20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.not_topAPConjecture_3_20

/-- info: 'AdmissiblePrescribable.Final.not_topAPConjecture_6_18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.not_topAPConjecture_6_18

/-- info: 'AdmissiblePrescribable.Final.counterexample_3_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.counterexample_3_8

/-- info: 'AdmissiblePrescribable.Final.counterexample_3_20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.counterexample_3_20

/-- info: 'AdmissiblePrescribable.Final.counterexample_6_18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.counterexample_6_18

/-- info: 'AdmissiblePrescribable.Final.theorem_8_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_8_1

/-- info: 'AdmissiblePrescribable.Final.lemma_8_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.lemma_8_2

/-- info: 'AdmissiblePrescribable.Final.corollary_8_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.corollary_8_3

/-- info: 'AdmissiblePrescribable.Final.theorem_8_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_8_4

/-- info: 'AdmissiblePrescribable.Final.theorem_8_4_unbalanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_8_4_unbalanced

/-- info: 'AdmissiblePrescribable.Final.theorem_9_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_9_2

/-- info: 'AdmissiblePrescribable.Final.theorem_9_2_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_9_2_admissible

/-- info: 'AdmissiblePrescribable.Final.theorem_1_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_1_8

/-- info: 'AdmissiblePrescribable.Final.theorem_9_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_9_4

/-- info: 'AdmissiblePrescribable.Final.theorem_9_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_9_5

/-- info: 'AdmissiblePrescribable.Final.theorem_9_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_9_7

/-- info: 'AdmissiblePrescribable.Final.theorem_9_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_9_8

/-- info: 'AdmissiblePrescribable.Final.theorem_9_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_9_1

/-- info: 'AdmissiblePrescribable.Final.problem_9_3_of_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.problem_9_3_of_balanced

/-- info: 'AdmissiblePrescribable.Final.problem_9_3_iff_of_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.problem_9_3_iff_of_balanced

/-- info: 'AdmissiblePrescribable.Final.problem_9_3_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.problem_9_3_two

/-- info: 'AdmissiblePrescribable.Final.problem_9_3_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.problem_9_3_optimal

/-- info: 'AdmissiblePrescribable.Final.problem_9_3_balanced_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.problem_9_3_balanced_optimal

/-- info: 'AdmissiblePrescribable.Final.theorem_9_7_elementaryAbelian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_9_7_elementaryAbelian

/-- info: 'AdmissiblePrescribable.Final.theorem_9_7_cycleJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_9_7_cycleJoin

/-- info: 'AdmissiblePrescribable.Final.theorem_9_8_basuGhosh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_9_8_basuGhosh



-- Theorem 1.3 (Blueprint Thm. 9.1), with (OZ) and (AKS) as hypotheses.
#check AdmissiblePrescribable.theorem_1_3

/-- info: 'AdmissiblePrescribable.theorem_1_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_3

-- Theorem 1.3 for prime r, unconditional (Blueprint Cor. 9.3).
#check AdmissiblePrescribable.theorem_1_3_prime

/-- info: 'AdmissiblePrescribable.theorem_1_3_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_3_prime

-- Prop. 6.5 (Case A).
#check AdmissiblePrescribable.exists_srMap_caseA

/-- info: 'AdmissiblePrescribable.exists_srMap_caseA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.exists_srMap_caseA

-- Prop. 7.1 (Case B, from (AKS)).
#check AdmissiblePrescribable.exists_srMap_caseB

/-- info: 'AdmissiblePrescribable.exists_srMap_caseB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.exists_srMap_caseB

-- Prop. 8.5 ("if", from (OZ)).
#check AdmissiblePrescribable.not_exists_srMap_of_le_sum_dhat

/-- info: 'AdmissiblePrescribable.not_exists_srMap_of_le_sum_dhat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.not_exists_srMap_of_le_sum_dhat

-- Theorem 3.1 (= Theorem 1.5): existence of maps on Π_N when ∑ d̂ < (r-1)d.
#check AdmissiblePrescribable.theorem_3_1

/-- info: 'AdmissiblePrescribable.theorem_3_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_3_1

-- Theorem 1.5.
#check AdmissiblePrescribable.theorem_1_5

/-- info: 'AdmissiblePrescribable.theorem_1_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_5

-- Existence of maps on Π_N if ∑ d̂ < (r-1)d or r is not a prime power (uses (AKS)).
#check AdmissiblePrescribable.exists_srMap_PiSet_SW

/-- info: 'AdmissiblePrescribable.exists_srMap_PiSet_SW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.exists_srMap_PiSet_SW

-- Theorem 3.1 for a complex K on the vertices of Δ_N.
#check AdmissiblePrescribable.theorem_3_1_cx

/-- info: 'AdmissiblePrescribable.theorem_3_1_cx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_3_1_cx

-- Combined existence for a complex K.
#check AdmissiblePrescribable.exists_srMap_PiK_SW

/-- info: 'AdmissiblePrescribable.exists_srMap_PiK_SW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.exists_srMap_PiK_SW

-- Lemma 8.2 in full: Φ⁻¹(0) = Σ.
#check AdmissiblePrescribable.lemma_8_2

/-- info: 'AdmissiblePrescribable.lemma_8_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.lemma_8_2

-- Theorem 8.1 (balanced AP), with (OZ) as hypothesis.
#check AdmissiblePrescribable.theorem_8_1

/-- info: 'AdmissiblePrescribable.theorem_8_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_8_1

-- Theorem 8.1 for ∑ dᵢ ≥ (r-1)d.
#check AdmissiblePrescribable.theorem_8_1_of_le

/-- info: 'AdmissiblePrescribable.theorem_8_1_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_8_1_of_le

-- Theorem 8.1 for prime r, unconditional.
#check AdmissiblePrescribable.theorem_8_1_prime

/-- info: 'AdmissiblePrescribable.theorem_8_1_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_8_1_prime

-- Theorem 1.2 (i), with (OZ) as hypothesis.
#check AdmissiblePrescribable.theorem_1_2_i

/-- info: 'AdmissiblePrescribable.theorem_1_2_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_2_i

-- Theorem 1.2 (i) for prime r, unconditional.
#check AdmissiblePrescribable.theorem_1_2_i_prime

/-- info: 'AdmissiblePrescribable.theorem_1_2_i_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_2_i_prime

-- Corollary 8.3, unconditional.
#check AdmissiblePrescribable.corollary_8_3

/-- info: 'AdmissiblePrescribable.corollary_8_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.corollary_8_3

-- Theorem 9.5 (affine orbit collapse, colorful Carathéodory).
#check AdmissiblePrescribable.theorem_9_5

/-- info: 'AdmissiblePrescribable.theorem_9_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_9_5

-- Theorem 9.4 (Soberón).
#check AdmissiblePrescribable.theorem_9_4

/-- info: 'AdmissiblePrescribable.theorem_9_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_9_4

-- Theorem 9.7 (continuous orbit collapse, r prime), unconditional.
#check AdmissiblePrescribable.theorem_9_7

/-- info: 'AdmissiblePrescribable.theorem_9_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_9_7

-- Theorem 9.8 (failure for composite r), with OzaydinCyclicStatement.
#check AdmissiblePrescribable.theorem_9_8

/-- info: 'AdmissiblePrescribable.theorem_9_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_9_8

-- Theorem 4.3 / 1.6, "only if" (test map), unconditional.
#check AdmissiblePrescribable.exists_srMap_of_noCoincidence

/-- info: 'AdmissiblePrescribable.exists_srMap_of_noCoincidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.exists_srMap_of_noCoincidence

-- Theorem 4.3, with MWInput for "if".
#check AdmissiblePrescribable.theorem_4_3

/-- info: 'AdmissiblePrescribable.theorem_4_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_4_3

-- Theorem 1.6 (a), with MWInput.
#check AdmissiblePrescribable.theorem_1_6_a

/-- info: 'AdmissiblePrescribable.theorem_1_6_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_6_a

-- Theorem 4.2, with MWInput.
#check AdmissiblePrescribable.theorem_4_2

/-- info: 'AdmissiblePrescribable.theorem_4_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_4_2

-- Theorem 1.4 (a), with MWInput and AKSStatement.
#check AdmissiblePrescribable.theorem_1_4_a

/-- info: 'AdmissiblePrescribable.theorem_1_4_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_4_a

-- Theorem 1.2 (ii.a), with MWInput and AKSStatement.
#check AdmissiblePrescribable.theorem_1_2_ii_a

/-- info: 'AdmissiblePrescribable.theorem_1_2_ii_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_2_ii_a

-- The AP-conjecture fails for r = 3, d = 20, (12, 14, 14), given MWInput.
#check AdmissiblePrescribable.not_topAPConjecture_of_MW_3_20

/-- info: 'AdmissiblePrescribable.not_topAPConjecture_of_MW_3_20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.not_topAPConjecture_of_MW_3_20

-- The AP-conjecture fails for r = 6, d = 18, (15, …, 15), given MWInput and AKSStatement.
#check AdmissiblePrescribable.not_topAPConjecture_of_MW_AKS_6_18

/-- info: 'AdmissiblePrescribable.not_topAPConjecture_of_MW_AKS_6_18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.not_topAPConjecture_of_MW_AKS_6_18

-- Theorem 4.1 (lower bound), with PerlesSigronStatement.
#check AdmissiblePrescribable.theorem_4_1

/-- info: 'AdmissiblePrescribable.theorem_4_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_4_1

-- Theorem 4.1 (lower bound), unconditional.
#check AdmissiblePrescribable.theorem_4_1'

/-- info: 'AdmissiblePrescribable.theorem_4_1'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_4_1'

-- Theorem 9.2, with PorStatement.
#check AdmissiblePrescribable.theorem_9_2

/-- info: 'AdmissiblePrescribable.theorem_9_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_9_2

-- Theorem 9.2 for admissible tuples, with PorStatement.
#check AdmissiblePrescribable.theorem_9_2_admissible

/-- info: 'AdmissiblePrescribable.theorem_9_2_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_9_2_admissible

-- Theorem 1.8 (the affine AP-conjecture holds), with PorStatement.
#check AdmissiblePrescribable.theorem_1_8

/-- info: 'AdmissiblePrescribable.theorem_1_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_8

-- Theorem 9.2, unconditional.
#check AdmissiblePrescribable.theorem_9_2'

/-- info: 'AdmissiblePrescribable.theorem_9_2'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_9_2'

-- Theorem 9.2 for admissible tuples, unconditional.
#check AdmissiblePrescribable.theorem_9_2_admissible'

/-- info: 'AdmissiblePrescribable.theorem_9_2_admissible'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_9_2_admissible'

-- Theorem 1.8 (the affine AP-conjecture holds), unconditional.
#check AdmissiblePrescribable.theorem_1_8'

/-- info: 'AdmissiblePrescribable.theorem_1_8'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_8'

-- Lemma 2.3 for Theorem 8.4: a counterexample gives an S_r-map Sigma -> W^{d+1} \ 0.
#check AdmissiblePrescribable.exists_srMap_SigmaSet_of_not_topPrescribableAt

/-- info: 'AdmissiblePrescribable.exists_srMap_SigmaSet_of_not_topPrescribableAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.exists_srMap_SigmaSet_of_not_topPrescribableAt

-- Theorem 8.4, prime powers, only the counterexample as hypothesis.
#check AdmissiblePrescribable.theorem_8_4'

/-- info: 'AdmissiblePrescribable.theorem_8_4'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_8_4'

-- Theorem 8.4, every unbalanced tuple, prime powers, unconditional.
#check AdmissiblePrescribable.theorem_8_4_unbalanced'

/-- info: 'AdmissiblePrescribable.theorem_8_4_unbalanced'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_8_4_unbalanced'

-- Theorem 8.4, codimension-3 route, MWInput only.
#check AdmissiblePrescribable.theorem_8_4_codim3'

/-- info: 'AdmissiblePrescribable.theorem_8_4_codim3'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_8_4_codim3'

-- Theorem 1.3 for r a prime power, unconditional.
#check AdmissiblePrescribable.theorem_1_3_primePow

/-- info: 'AdmissiblePrescribable.theorem_1_3_primePow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_3_primePow

-- Theorem 1.3 with AKSStatement r only.
#check AdmissiblePrescribable.theorem_1_3'

/-- info: 'AdmissiblePrescribable.theorem_1_3'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_3'

-- Proposition A.1: the paper's quotient model of hocolim(G) is 𝔖_r-homeomorphic to the join 𝓗.
#check AdmissiblePrescribable.HocolimG.homeomorph
#check AdmissiblePrescribable.HocolimG.homeomorph_equivariant

/-- info: 'AdmissiblePrescribable.HocolimG.homeomorph_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.HocolimG.homeomorph_equivariant

/-- info: 'AdmissiblePrescribable.exists_srMap_HocolimG_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.exists_srMap_HocolimG_iff

-- The join is the classical join X × Y × [0,1]/∼ (end of App. A).
#check AdmissiblePrescribable.classicalJoin_hocolim

/-- info: 'AdmissiblePrescribable.classicalJoin_hocolim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.classicalJoin_hocolim

-- Theorem 1.3 for the paper's Bousfield–Kan model of hocolim(G), with (OZ) and (AKS).
#check AdmissiblePrescribable.theorem_1_3_bk

/-- info: 'AdmissiblePrescribable.theorem_1_3_bk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_3_bk

-- Theorem 1.3 for prime r and the Bousfield–Kan model, unconditional.
#check AdmissiblePrescribable.theorem_1_3_prime_bk

/-- info: 'AdmissiblePrescribable.theorem_1_3_prime_bk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_3_prime_bk

-- Theorem 1.3 for r a prime power and the Bousfield–Kan model, unconditional.
#check AdmissiblePrescribable.theorem_1_3_primePow_bk

/-- info: 'AdmissiblePrescribable.theorem_1_3_primePow_bk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_3_primePow_bk

-- Theorem 1.3 for the Bousfield–Kan model with AKSStatement r only.
#check AdmissiblePrescribable.theorem_1_3'_bk

/-- info: 'AdmissiblePrescribable.theorem_1_3'_bk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_3'_bk

-- Theorem 8.1 for prime powers, unconditional.
#check AdmissiblePrescribable.theorem_8_1'

/-- info: 'AdmissiblePrescribable.theorem_8_1'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_8_1'

-- Theorem 8.1 (sum >= (r-1)d) for prime powers, unconditional.
#check AdmissiblePrescribable.theorem_8_1_of_le'

/-- info: 'AdmissiblePrescribable.theorem_8_1_of_le'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_8_1_of_le'

-- Theorem 1.2 (i) for prime powers, unconditional.
#check AdmissiblePrescribable.theorem_1_2_i'

/-- info: 'AdmissiblePrescribable.theorem_1_2_i'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_2_i'

-- Theorem 9.8, unconditional.
#check AdmissiblePrescribable.theorem_9_8'

/-- info: 'AdmissiblePrescribable.theorem_9_8'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_9_8'

-- Theorem 8.4, connectivity (both models of Sigma), with VolovikovStatement.
#check AdmissiblePrescribable.not_isNConnected_sigma

/-- info: 'AdmissiblePrescribable.not_isNConnected_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.not_isNConnected_sigma

-- Theorem 8.4, non-shellability, with VolovikovStatement.
#check AdmissiblePrescribable.not_isShellable_sigmaCx

/-- info: 'AdmissiblePrescribable.not_isShellable_sigmaCx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.not_isShellable_sigmaCx

-- Theorem 8.4 (conditional on a counterexample), with VolovikovStatement.
#check AdmissiblePrescribable.theorem_8_4

/-- info: 'AdmissiblePrescribable.theorem_8_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_8_4

-- Theorem 8.4 for r prime (conditional on a counterexample), no other hypothesis.
#check AdmissiblePrescribable.theorem_8_4_prime

/-- info: 'AdmissiblePrescribable.theorem_8_4_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_8_4_prime

-- Theorem 8.4 in the codimension-3 range, with MWInput and VolovikovStatement.
#check AdmissiblePrescribable.theorem_8_4_codim3

/-- info: 'AdmissiblePrescribable.theorem_8_4_codim3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_8_4_codim3

-- Theorem 8.4 in the codimension-3 range for r prime, with MWInput.
#check AdmissiblePrescribable.theorem_8_4_codim3_prime

/-- info: 'AdmissiblePrescribable.theorem_8_4_codim3_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_8_4_codim3_prime

-- Theorem 8.4 for every unbalanced tuple with sum (r-1)d, with VolovikovStatement only.
#check AdmissiblePrescribable.theorem_8_4_unbalanced

/-- info: 'AdmissiblePrescribable.theorem_8_4_unbalanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_8_4_unbalanced

-- Theorem 8.4 for every unbalanced tuple with sum (r-1)d, r prime.
#check AdmissiblePrescribable.theorem_8_4_unbalanced_prime

/-- info: 'AdmissiblePrescribable.theorem_8_4_unbalanced_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_8_4_unbalanced_prime

-- Thm. 7.1 (1) => (2), with PLApproxStatement only.
#check AdmissiblePrescribable.exists_srMap_of_noCoincidenceEq

/-- info: 'AdmissiblePrescribable.exists_srMap_of_noCoincidenceEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.exists_srMap_of_noCoincidenceEq

-- Thm. 7.1 (2) => (1), for dim sigma_i <= d_i.
#check AdmissiblePrescribable.exists_noCoincidence_of_srMap

/-- info: 'AdmissiblePrescribable.exists_noCoincidence_of_srMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.exists_noCoincidence_of_srMap

-- Thm. 7.1.
#check AdmissiblePrescribable.theorem_7_1

/-- info: 'AdmissiblePrescribable.theorem_7_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_7_1

-- Thm. 1.6 (b).
#check AdmissiblePrescribable.theorem_1_6_b

/-- info: 'AdmissiblePrescribable.theorem_1_6_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_6_b

-- Thm. 7.2 (improved counterexamples).
#check AdmissiblePrescribable.theorem_7_2

/-- info: 'AdmissiblePrescribable.theorem_7_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_7_2

-- Thm. 7.2 without the unbalanced hypothesis, r not a prime power.
#check AdmissiblePrescribable.theorem_7_2_of_not_isPrimePow

/-- info: 'AdmissiblePrescribable.theorem_7_2_of_not_isPrimePow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_7_2_of_not_isPrimePow

-- Thm. 1.4 (b).
#check AdmissiblePrescribable.theorem_1_4_b

/-- info: 'AdmissiblePrescribable.theorem_1_4_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_4_b

-- Thm. 1.2 (ii.b).
#check AdmissiblePrescribable.theorem_1_2_ii_b

/-- info: 'AdmissiblePrescribable.theorem_1_2_ii_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_2_ii_b

-- The AP-conjecture fails for r = 3, d = 8, (4, 6, 6), given the codimension-2 hypotheses.
#check AdmissiblePrescribable.not_topAPConjecture_of_codim2_3_8

/-- info: 'AdmissiblePrescribable.not_topAPConjecture_of_codim2_3_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.not_topAPConjecture_of_codim2_3_8

-- Lemma 5.1 and Thm. 6.1 from the bundle `Codim2Inputs` of codimension-2 inputs (all proved).
#check AdmissiblePrescribable.Codim2Inputs.globalDisjunction
#check AdmissiblePrescribable.Codim2Inputs.fingerMove

/-- info: 'AdmissiblePrescribable.Codim2Inputs.globalDisjunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Codim2Inputs.globalDisjunction

/-- info: 'AdmissiblePrescribable.Codim2Inputs.fingerMove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Codim2Inputs.fingerMove

-- Thm. 7.1 from `Codim2Inputs`.
#check AdmissiblePrescribable.theorem_7_1_cited

/-- info: 'AdmissiblePrescribable.theorem_7_1_cited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_7_1_cited

-- Thm. 1.6 (b) from `Codim2Inputs`.
#check AdmissiblePrescribable.theorem_1_6_b_cited

/-- info: 'AdmissiblePrescribable.theorem_1_6_b_cited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_6_b_cited

-- Thm. 7.2 from `Codim2Inputs`.
#check AdmissiblePrescribable.theorem_7_2_cited

/-- info: 'AdmissiblePrescribable.theorem_7_2_cited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_7_2_cited

-- remark after Thm. 7.2 from `Codim2Inputs`.
#check AdmissiblePrescribable.theorem_7_2_of_not_isPrimePow_cited

/-- info: 'AdmissiblePrescribable.theorem_7_2_of_not_isPrimePow_cited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_7_2_of_not_isPrimePow_cited

-- Thm. 1.4 (b) from `Codim2Inputs`.
#check AdmissiblePrescribable.theorem_1_4_b_cited

/-- info: 'AdmissiblePrescribable.theorem_1_4_b_cited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_4_b_cited

-- Thm. 1.2 (ii.b) from `Codim2Inputs`.
#check AdmissiblePrescribable.theorem_1_2_ii_b_cited

/-- info: 'AdmissiblePrescribable.theorem_1_2_ii_b_cited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_2_ii_b_cited

-- the AP-conjecture fails for r = 3, d = 8, (4, 6, 6), from `Codim2Inputs`.
#check AdmissiblePrescribable.not_topAPConjecture_of_codim2_3_8_cited

/-- info: 'AdmissiblePrescribable.not_topAPConjecture_of_codim2_3_8_cited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.not_topAPConjecture_of_codim2_3_8_cited

-- `MWInput` from the codimension-2 inputs, the paper's Thm. 6.1 in codimension ≥ 3 and
-- `MWPosInput` (only `∑ dᵢ > (r-1)d` needs Skopenkov's theorem).
#check AdmissiblePrescribable.mwInput_of_parts

/-- info: 'AdmissiblePrescribable.mwInput_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.mwInput_of_parts

-- the case `∑ dᵢ = (r-1)d` of `MWInput` is a case of the paper's Thm. 1.6 (b).
#check AdmissiblePrescribable.exists_noCoincidence_of_sum_eq

/-- info: 'AdmissiblePrescribable.exists_noCoincidence_of_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.exists_noCoincidence_of_sum_eq

-- the paper's explicit counterexamples to Conjecture 1.1 without `MWInput`.
#check AdmissiblePrescribable.not_topAPConjecture_of_codim2_3_20
#check AdmissiblePrescribable.not_topAPConjecture_of_codim2_AKS_6_18

/-- info: 'AdmissiblePrescribable.not_topAPConjecture_of_codim2_3_20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.not_topAPConjecture_of_codim2_3_20

/--
info: 'AdmissiblePrescribable.not_topAPConjecture_of_codim2_AKS_6_18' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AdmissiblePrescribable.not_topAPConjecture_of_codim2_AKS_6_18

-- Theorem 6.1 in codimension ≥ 3 is a case of `GlobalDisjunctionStmt`, and gives
-- Theorem 1.4 (b) for `dᵢ ≤ d - 3`.
#check AdmissiblePrescribable.theorem_1_4_b_codim3

/-- info: 'AdmissiblePrescribable.theorem_1_4_b_codim3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_4_b_codim3

-- Codim. 3 from the codimension-2 inputs.
#check AdmissiblePrescribable.mwInput_of_codim2Inputs

/-- info: 'AdmissiblePrescribable.mwInput_of_codim2Inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.mwInput_of_codim2Inputs

-- Codim. 3 from the codimension-2 inputs.
#check AdmissiblePrescribable.not_topAPConjecture_3_20_cited

/-- info: 'AdmissiblePrescribable.not_topAPConjecture_3_20_cited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.not_topAPConjecture_3_20_cited

-- Codim. 3 from the codimension-2 inputs.
#check AdmissiblePrescribable.not_topAPConjecture_AKS_6_18_cited

/-- info: 'AdmissiblePrescribable.not_topAPConjecture_AKS_6_18_cited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.not_topAPConjecture_AKS_6_18_cited

-- Codim. 3 from the codimension-2 inputs.
#check AdmissiblePrescribable.Codim2Inputs.globalDisjunctionStmt3

/-- info: 'AdmissiblePrescribable.Codim2Inputs.globalDisjunctionStmt3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Codim2Inputs.globalDisjunctionStmt3

-- Lemma 5.1 from `PLApproxStatement` alone; `Codim2Inputs` without `DifferenceCochainStatement`.
#check AdmissiblePrescribable.Codim2Inputs.of_noDC

/-- info: 'AdmissiblePrescribable.Codim2Inputs.of_noDC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Codim2Inputs.of_noDC

-- `Codim2Inputs` from `PLApproxStatement` and the PL inputs of Thm. 6.1 (`ObstructionStatement` and
-- `DifferenceCochainStatement` are theorems); Theorems 7.1 and 1.6 (b) from these inputs only.
#check AdmissiblePrescribable.Codim2Inputs.of_pl
#check AdmissiblePrescribable.theorem_7_1_pl
#check AdmissiblePrescribable.theorem_1_6_b_pl

/-- info: 'AdmissiblePrescribable.Codim2Inputs.of_pl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Codim2Inputs.of_pl

/-- info: 'AdmissiblePrescribable.theorem_7_1_pl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_7_1_pl

/-- info: 'AdmissiblePrescribable.theorem_1_6_b_pl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_6_b_pl

-- `PLApproxStatement` from the Core Lemma `TransverseStatement` (proved below:
-- `dense_transverseAt`); Lemma 5.1, Theorems 7.1 and 1.6 (b) from it (and the PL inputs of Thm.
-- 6.1).
#check AdmissiblePrescribable.Codim2Inputs.of_transverse
#check AdmissiblePrescribable.theorem_7_1_transverse
#check AdmissiblePrescribable.theorem_1_6_b_transverse

/-- info: 'AdmissiblePrescribable.Codim2Inputs.of_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Codim2Inputs.of_transverse

/-- info: 'AdmissiblePrescribable.theorem_7_1_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_7_1_transverse

/-- info: 'AdmissiblePrescribable.theorem_1_6_b_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_6_b_transverse

-- The Core Lemma; `PLApproxStatement` is a theorem; Lemma 5.1 unconditional; `Codim2Inputs`,
-- Theorems 7.1 and 1.6 (b) from the PL inputs of Thm. 6.1 only.
#check AdmissiblePrescribable.Codim2Inputs.of_C
#check AdmissiblePrescribable.theorem_7_1_C
#check AdmissiblePrescribable.theorem_1_6_b_C

/-- info: 'AdmissiblePrescribable.Codim2Inputs.of_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Codim2Inputs.of_C

/-- info: 'AdmissiblePrescribable.theorem_7_1_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_7_1_C

/-- info: 'AdmissiblePrescribable.theorem_1_6_b_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_6_b_C

-- (AKS) proved: `AKSStatement r` for every `r`, and the results with it discharged, among them
-- Theorem 1.3 with no hypotheses.
#check AdmissiblePrescribable.theorem_1_3_unconditional
#check AdmissiblePrescribable.theorem_1_3_unconditional_bk
#check AdmissiblePrescribable.exists_srMap_caseB_noAKS
#check AdmissiblePrescribable.theorem_1_4_a_noAKS
#check AdmissiblePrescribable.theorem_1_2_ii_a_noAKS
#check AdmissiblePrescribable.not_topAPConjecture_of_MW_6_18
#check AdmissiblePrescribable.not_topAPConjecture_6_18_cited
#check AdmissiblePrescribable.theorem_7_2_of_not_isPrimePow_cited_noAKS
#check AdmissiblePrescribable.theorem_1_4_b_cited_noAKS
#check AdmissiblePrescribable.theorem_1_2_ii_b_cited_noAKS

/-- info: 'AdmissiblePrescribable.theorem_1_3_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_3_unconditional

/-- info: 'AdmissiblePrescribable.theorem_1_3_unconditional_bk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_3_unconditional_bk

/-- info: 'AdmissiblePrescribable.exists_srMap_caseB_noAKS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.exists_srMap_caseB_noAKS

/-- info: 'AdmissiblePrescribable.theorem_1_4_a_noAKS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_4_a_noAKS

/-- info: 'AdmissiblePrescribable.theorem_1_2_ii_a_noAKS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_2_ii_a_noAKS

/-- info: 'AdmissiblePrescribable.not_topAPConjecture_of_MW_6_18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.not_topAPConjecture_of_MW_6_18

/-- info: 'AdmissiblePrescribable.not_topAPConjecture_6_18_cited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.not_topAPConjecture_6_18_cited

/--
info: 'AdmissiblePrescribable.theorem_7_2_of_not_isPrimePow_cited_noAKS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_7_2_of_not_isPrimePow_cited_noAKS

/-- info: 'AdmissiblePrescribable.theorem_1_4_b_cited_noAKS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_4_b_cited_noAKS

/-- info: 'AdmissiblePrescribable.theorem_1_2_ii_b_cited_noAKS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_2_ii_b_cited_noAKS

-- The `∑ dᵢ = (r-1)d` instances of Thms. 4.3/1.6 (a), 4.2, 1.4 (a),
-- 1.2 (ii.a) from Codim2Inputs (or C1, C2, C4′, C5), without MWInput / MWPosInput.
#check AdmissiblePrescribable.theorem_4_3_eq
#check AdmissiblePrescribable.theorem_1_6_a_eq
#check AdmissiblePrescribable.theorem_4_2_eq
#check AdmissiblePrescribable.theorem_1_4_a_eq
#check AdmissiblePrescribable.theorem_1_2_ii_a_eq
#check AdmissiblePrescribable.theorem_4_3_eq_C
#check AdmissiblePrescribable.theorem_1_6_a_eq_C
#check AdmissiblePrescribable.theorem_4_2_eq_C
#check AdmissiblePrescribable.theorem_1_4_a_eq_C
#check AdmissiblePrescribable.theorem_1_2_ii_a_eq_C

/-- info: 'AdmissiblePrescribable.theorem_4_3_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_4_3_eq

/-- info: 'AdmissiblePrescribable.theorem_1_6_a_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_6_a_eq

/-- info: 'AdmissiblePrescribable.theorem_4_2_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_4_2_eq

/-- info: 'AdmissiblePrescribable.theorem_1_4_a_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_4_a_eq

/-- info: 'AdmissiblePrescribable.theorem_1_2_ii_a_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_2_ii_a_eq

/-- info: 'AdmissiblePrescribable.theorem_4_3_eq_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_4_3_eq_C

/-- info: 'AdmissiblePrescribable.theorem_1_6_a_eq_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_6_a_eq_C

/-- info: 'AdmissiblePrescribable.theorem_4_2_eq_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_4_2_eq_C

/-- info: 'AdmissiblePrescribable.theorem_1_4_a_eq_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_4_a_eq_C

/-- info: 'AdmissiblePrescribable.theorem_1_2_ii_a_eq_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_2_ii_a_eq_C

-- C5 (`GPApproxRelStatement`) proved from the relative Core Lemma (`PLGen/`):
-- triangulation of the cells along `A` and the pieces of `h`, two centroid subdivisions, generic
-- vertex values outside `A`.
#check AdmissiblePrescribable.Codim2Inputs.of_C124
#check AdmissiblePrescribable.theorem_7_1_C124
#check AdmissiblePrescribable.theorem_1_6_b_C124

/-- info: 'AdmissiblePrescribable.Codim2Inputs.of_C124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Codim2Inputs.of_C124

/-- info: 'AdmissiblePrescribable.theorem_7_1_C124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_7_1_C124

/-- info: 'AdmissiblePrescribable.theorem_1_6_b_C124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_6_b_C124

-- C4′ (`GPExtendStatement`) proved from the relative Core Lemma (`PLGen/C4.lean`):
-- interpolation in the cube coordinates of the ball chart, the RCL at minimal points of the
-- deduplicated carrier family (fixed carriers may repeat and degenerate; (GP-fix) from
-- `fixed_block_bound_gen`).
#check AdmissiblePrescribable.Codim2Inputs.of_C12
#check AdmissiblePrescribable.theorem_7_1_C12
#check AdmissiblePrescribable.theorem_1_6_b_C12
#check AdmissiblePrescribable.theorem_4_3_eq_C12
#check AdmissiblePrescribable.theorem_1_6_a_eq_C12
#check AdmissiblePrescribable.theorem_4_2_eq_C12
#check AdmissiblePrescribable.theorem_1_4_a_eq_C12
#check AdmissiblePrescribable.theorem_1_2_ii_a_eq_C12

/-- info: 'AdmissiblePrescribable.Codim2Inputs.of_C12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Codim2Inputs.of_C12

/-- info: 'AdmissiblePrescribable.theorem_7_1_C12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_7_1_C12

/-- info: 'AdmissiblePrescribable.theorem_1_6_b_C12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_6_b_C12

/-- info: 'AdmissiblePrescribable.theorem_4_3_eq_C12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_4_3_eq_C12

/-- info: 'AdmissiblePrescribable.theorem_1_6_a_eq_C12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_6_a_eq_C12

/-- info: 'AdmissiblePrescribable.theorem_4_2_eq_C12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_4_2_eq_C12

/-- info: 'AdmissiblePrescribable.theorem_1_4_a_eq_C12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_4_a_eq_C12

/-- info: 'AdmissiblePrescribable.theorem_1_2_ii_a_eq_C12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_2_ii_a_eq_C12

-- Theorem C (not in the paper): Thm. 4.2
-- without MWInput and the range, and the "d̂ not admissible" disjunct of Thms. 1.4 (a), 1.2 (ii.a)
-- without MWInput, AKSStatement and the range (`Results/TheoremC.lean`).
#check AdmissiblePrescribable.theorem_C
#check AdmissiblePrescribable.theorem_4_2_noMW
#check AdmissiblePrescribable.not_topPrescribable_of_sum_dhat_lt
#check AdmissiblePrescribable.not_topPrescribable_of_not_admissible_dhat
#check AdmissiblePrescribable.theorem_1_4_a_noMW
#check AdmissiblePrescribable.theorem_1_2_ii_a_noMW
#check AdmissiblePrescribable.ThmC.exists_coneGP

/-- info: 'AdmissiblePrescribable.theorem_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_C

/-- info: 'AdmissiblePrescribable.theorem_4_2_noMW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_4_2_noMW

/-- info: 'AdmissiblePrescribable.not_topPrescribable_of_sum_dhat_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.not_topPrescribable_of_sum_dhat_lt

/-- info: 'AdmissiblePrescribable.not_topPrescribable_of_not_admissible_dhat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.not_topPrescribable_of_not_admissible_dhat

/-- info: 'AdmissiblePrescribable.theorem_1_4_a_noMW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_4_a_noMW

/-- info: 'AdmissiblePrescribable.theorem_1_2_ii_a_noMW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_2_ii_a_noMW

/-- info: 'AdmissiblePrescribable.ThmC.exists_coneGP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.ThmC.exists_coneGP

/-! ## The MWPos bridge (`AdmissiblePrescribable/MWPos/`)

The endpoints of this paper on the inputs of the MWPos program (`lib/TopComb/MW/`): the
codimension-3 results from the interfaces of the globalization
(`AdmissiblePrescribable/MWPos/Global.lean`, `…/GlobalEndpoints.lean`), and `MWInput` from the
library's `MWPosInput` theorems (`AdmissiblePrescribable/MWPos/Final.lean`, `…/LMLFinal.lean`):
`MWInput 2 d`, and `MWInput r d` for all `r`, `d` (LML is proved for every `k`,
`TopComb.MW.lmlInput`; its guards are in the library's `Audit/LML.lean`). -/

#check AdmissiblePrescribable.MWPos.theorem_4_3_of_local

/-- info: 'AdmissiblePrescribable.MWPos.theorem_4_3_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.MWPos.theorem_4_3_of_local

#check AdmissiblePrescribable.MWPos.theorem_1_6_a_of_local

/-- info: 'AdmissiblePrescribable.MWPos.theorem_1_6_a_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.MWPos.theorem_1_6_a_of_local

#check AdmissiblePrescribable.MWPos.theorem_4_2_of_local

/-- info: 'AdmissiblePrescribable.MWPos.theorem_4_2_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.MWPos.theorem_4_2_of_local

#check AdmissiblePrescribable.MWPos.theorem_1_4_a_of_local

/-- info: 'AdmissiblePrescribable.MWPos.theorem_1_4_a_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.MWPos.theorem_1_4_a_of_local

#check AdmissiblePrescribable.MWPos.theorem_1_2_ii_a_of_local

/-- info: 'AdmissiblePrescribable.MWPos.theorem_1_2_ii_a_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.MWPos.theorem_1_2_ii_a_of_local

#check AdmissiblePrescribable.MWPos.mwInput_of_local_C

/-- info: 'AdmissiblePrescribable.MWPos.mwInput_of_local_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.MWPos.mwInput_of_local_C

#check AdmissiblePrescribable.MWPos.theorem_4_3_of_local_C

/-- info: 'AdmissiblePrescribable.MWPos.theorem_4_3_of_local_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.MWPos.theorem_4_3_of_local_C

-- C1-routed endpoints of 2612.02152's codimension-3 results.

#check AdmissiblePrescribable.MWPos.theorem_1_6_a_of_local_C

/-- info: 'AdmissiblePrescribable.MWPos.theorem_1_6_a_of_local_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.MWPos.theorem_1_6_a_of_local_C

#check AdmissiblePrescribable.MWPos.theorem_4_2_of_local_C

/-- info: 'AdmissiblePrescribable.MWPos.theorem_4_2_of_local_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.MWPos.theorem_4_2_of_local_C

#check AdmissiblePrescribable.MWPos.theorem_1_4_a_of_local_C

/-- info: 'AdmissiblePrescribable.MWPos.theorem_1_4_a_of_local_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.MWPos.theorem_1_4_a_of_local_C

#check AdmissiblePrescribable.MWPos.theorem_1_2_ii_a_of_local_C

/-- info: 'AdmissiblePrescribable.MWPos.theorem_1_2_ii_a_of_local_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.MWPos.theorem_1_2_ii_a_of_local_C

#check AdmissiblePrescribable.MWPos.mwInput_all_of_open

/-- info: 'AdmissiblePrescribable.MWPos.mwInput_all_of_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.MWPos.mwInput_all_of_open

/-- `MWInput r d` for all `r`, `d`, from exactly the open statements. -/
example : (∀ k, TopComb.MW.L4.SurgStepStmt k) →
    ∀ r d, TopComb.MWInput r d :=
  AdmissiblePrescribable.MWPos.mwInput_all_of_open

#check AdmissiblePrescribable.MWPos.mwInput_all_of_lml

/-- info: 'AdmissiblePrescribable.MWPos.mwInput_all_of_lml' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.MWPos.mwInput_all_of_lml

#check AdmissiblePrescribable.MWPos.mwInput_two

/-- info: 'AdmissiblePrescribable.MWPos.mwInput_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.MWPos.mwInput_two

/-- `MWInput 2 d` unconditionally (with 2612.02152's proved C1). -/
example : ∀ d, TopComb.MWInput 2 d := AdmissiblePrescribable.MWPos.mwInput_two

-- LML(k) for every `k` gives `MWPosInput r d` (`TopComb.mwPosInput`) and with it `MWInput r d`
-- for all `r`, `d`.

#check AdmissiblePrescribable.MWPos.mwInput_all

/-- info: 'AdmissiblePrescribable.MWPos.mwInput_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.MWPos.mwInput_all

example : ∀ r d, TopComb.MWInput r d := AdmissiblePrescribable.MWPos.mwInput_all
