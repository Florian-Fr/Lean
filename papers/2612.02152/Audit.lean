import AdmissiblePrescribable

/-! # Axiom audit

Prints the final statements and checks that every one of them, and the main intermediate results,
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit.lean`.

To read the statements one needs the definitions in `AdmissiblePrescribable/Statement.lean` and
`AdmissiblePrescribable/Prescribable/Defs.lean`; the chessboard complex `sigmaCx`
(`Spaces/Chessboard.lean`, Theorem 8.4); the paper's Bousfield–Kan model `HocolimG` of
`hocolim(G)` with its action `bkAct` (`Spaces/BKModel.lean`, the `_bk` form of Theorem 1.3); the
input statements in `Prescribable/Inputs.lean` and `PL/Inputs.lean` (`MWPosInput` is the only one
that is not proved; `MWInput` is the statement of [paper, Thm. 4.3, ⇐]); and, for the
codimension-2 results, the definitions in `PL/` (cells, `twist`, `cobdry`, `IsGP`, `IsStrongGP`,
`localSign`, `phi`) and the statements `FingerMove`, `GlobalDisjunction` (`PL/Moves.lean`) and
`GlobalDisjunctionStmt` (`PLTop/Disjunction.lean`) of Lemma 5.1 and Theorem 6.1.

After the final results come the main intermediate results. Some intermediate forms take inputs
as hypotheses that are proved elsewhere in the project; the comments say so. -/

-- The final results (`Results/Final.lean`), one per result of the paper. The only hypothesis
-- that is not proved is `MWPosInput r d`, in the general codimension-3 forms.
#check AdmissiblePrescribable.Final.theorem_6_1
#check AdmissiblePrescribable.Final.theorem_6_1_stmt
#check AdmissiblePrescribable.Final.lemma_5_1
#check AdmissiblePrescribable.Final.corollary_5_2
#check AdmissiblePrescribable.Final.mwInput
#check AdmissiblePrescribable.Final.theorem_1_3
#check AdmissiblePrescribable.Final.theorem_1_3_bk
#check AdmissiblePrescribable.Final.theorem_1_5
#check AdmissiblePrescribable.Final.theorem_C
#check AdmissiblePrescribable.Final.theorem_4_1
#check AdmissiblePrescribable.Final.theorem_4_2
#check AdmissiblePrescribable.Final.theorem_4_3
#check AdmissiblePrescribable.Final.theorem_4_3_eq
#check AdmissiblePrescribable.Final.theorem_4_3_onlyIf
#check AdmissiblePrescribable.Final.theorem_1_6_a
#check AdmissiblePrescribable.Final.theorem_1_6_a_eq
#check AdmissiblePrescribable.Final.theorem_7_1
#check AdmissiblePrescribable.Final.theorem_1_6_b
#check AdmissiblePrescribable.Final.theorem_7_2
#check AdmissiblePrescribable.Final.theorem_7_2_of_not_isPrimePow
#check AdmissiblePrescribable.Final.theorem_1_2_i
#check AdmissiblePrescribable.Final.theorem_1_2_ii_a_dhat
#check AdmissiblePrescribable.Final.theorem_1_2_ii_a
#check AdmissiblePrescribable.Final.theorem_1_2_ii_a_eq
#check AdmissiblePrescribable.Final.theorem_1_2_ii_b
#check AdmissiblePrescribable.Final.theorem_1_4_a_dhat
#check AdmissiblePrescribable.Final.theorem_1_4_a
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

/-- info: 'AdmissiblePrescribable.Final.theorem_4_3_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_4_3_eq

/-- info: 'AdmissiblePrescribable.Final.theorem_4_3_onlyIf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_4_3_onlyIf

/-- info: 'AdmissiblePrescribable.Final.theorem_1_6_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Final.theorem_1_6_a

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

-- (OZ) for primes (Blueprint App. C).
#check AdmissiblePrescribable.ozaydinInput_of_prime

/-- info: 'AdmissiblePrescribable.ozaydinInput_of_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.ozaydinInput_of_prime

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

-- Lemma 2.3 (deleted-join lift), for Δ_N and for a complex K.
#check AdmissiblePrescribable.exists_srMap_Sigma_of_Pi

/-- info: 'AdmissiblePrescribable.exists_srMap_Sigma_of_Pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.exists_srMap_Sigma_of_Pi

#check AdmissiblePrescribable.exists_srMap_SigmaK_of_PiK

/-- info: 'AdmissiblePrescribable.exists_srMap_SigmaK_of_PiK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.exists_srMap_SigmaK_of_PiK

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

-- Lemma 9.6 (Dold), the ℤ/p case used in §9.1; core of ozaydinInput_of_prime.
#check AdmissiblePrescribable.lemma_9_6_cyclic

/-- info: 'AdmissiblePrescribable.lemma_9_6_cyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.lemma_9_6_cyclic

-- Theorem 9.7 (continuous orbit collapse, r prime), unconditional.
#check AdmissiblePrescribable.theorem_9_7

/-- info: 'AdmissiblePrescribable.theorem_9_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_9_7

-- Theorem 9.8 (failure for composite r), with OzaydinCyclicInput.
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

-- Theorem 1.4 (a), with MWInput and AKSInput.
#check AdmissiblePrescribable.theorem_1_4_a

/-- info: 'AdmissiblePrescribable.theorem_1_4_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_4_a

-- Theorem 1.2 (ii.a), with MWInput and AKSInput.
#check AdmissiblePrescribable.theorem_1_2_ii_a

/-- info: 'AdmissiblePrescribable.theorem_1_2_ii_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_2_ii_a

-- The AP-conjecture fails for r = 3, d = 20, (12, 14, 14), given MWInput.
#check AdmissiblePrescribable.not_topAPConjecture_of_MW_3_20

/-- info: 'AdmissiblePrescribable.not_topAPConjecture_of_MW_3_20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.not_topAPConjecture_of_MW_3_20

-- The AP-conjecture fails for r = 6, d = 18, (15, …, 15), given MWInput and AKSInput.
#check AdmissiblePrescribable.not_topAPConjecture_of_MW_AKS_6_18

/-- info: 'AdmissiblePrescribable.not_topAPConjecture_of_MW_AKS_6_18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.not_topAPConjecture_of_MW_AKS_6_18

-- Theorem 4.1 (lower bound), with PerlesSigronInput.
#check AdmissiblePrescribable.theorem_4_1

/-- info: 'AdmissiblePrescribable.theorem_4_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_4_1

-- Perles–Sigron: strong general position exists (= PerlesSigronInput), proved.
#check AdmissiblePrescribable.perlesSigronInput

/-- info: 'AdmissiblePrescribable.perlesSigronInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.perlesSigronInput

-- Theorem 4.1 (lower bound), unconditional.
#check AdmissiblePrescribable.theorem_4_1'

/-- info: 'AdmissiblePrescribable.theorem_4_1'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_4_1'

-- Colorful partitions with prescribed class sizes (proof of Thm 9.2), unconditional.
#check AdmissiblePrescribable.exists_colorful

/-- info: 'AdmissiblePrescribable.exists_colorful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.exists_colorful

-- The limiting argument: occurring partitions form a closed set.
#check AdmissiblePrescribable.isClosed_occurs

/-- info: 'AdmissiblePrescribable.isClosed_occurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.isClosed_occurs

-- Sanity check: PorInput holds for r = 1.
#check AdmissiblePrescribable.porInput_one

/-- info: 'AdmissiblePrescribable.porInput_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.porInput_one

-- Theorem 9.2, with PorInput.
#check AdmissiblePrescribable.theorem_9_2

/-- info: 'AdmissiblePrescribable.theorem_9_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_9_2

-- Theorem 9.2 for admissible tuples, with PorInput.
#check AdmissiblePrescribable.theorem_9_2_admissible

/-- info: 'AdmissiblePrescribable.theorem_9_2_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_9_2_admissible

-- Theorem 1.8 (the affine AP-conjecture holds), with PorInput.
#check AdmissiblePrescribable.theorem_1_8

/-- info: 'AdmissiblePrescribable.theorem_1_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_8

-- Pór's theorem, occurrence direction (= PorInput), proved for all r, d.
#check AdmissiblePrescribable.porInput

/-- info: 'AdmissiblePrescribable.porInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.porInput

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

-- Pór: colourful colourings occur in every long sequence in general position.
#check AdmissiblePrescribable.occurs_of_generic

/-- info: 'AdmissiblePrescribable.occurs_of_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.occurs_of_generic

-- Pór: colourful colourings of q-ordered sequences are Tverberg partitions.
#check AdmissiblePrescribable.tverberg_of_ordQ

/-- info: 'AdmissiblePrescribable.tverberg_of_ordQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.tverberg_of_ordQ

-- Pór, Thm 1.3: universality of stretched sequences.
#check AdmissiblePrescribable.universal

/-- info: 'AdmissiblePrescribable.universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.universal

-- Pór, Lemma 3.2: one stretching stage.
#check AdmissiblePrescribable.stage

/-- info: 'AdmissiblePrescribable.stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.stage

-- Pór, Lemma 2.1: linear functions along q-ordered sequences.
#check AdmissiblePrescribable.plines

/-- info: 'AdmissiblePrescribable.plines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.plines

-- Finite Ramsey theorem for hypergraphs.
#check AdmissiblePrescribable.ramsey_fin

/-- info: 'AdmissiblePrescribable.ramsey_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.ramsey_fin

-- Sequences in general position are dense.
#check AdmissiblePrescribable.dense_generic

/-- info: 'AdmissiblePrescribable.dense_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.dense_generic

-- Lemma 2.3 for Theorem 8.4: a counterexample gives an S_r-map Sigma -> W^{d+1} \ 0.
#check AdmissiblePrescribable.exists_srMap_SigmaSet_of_not_topPrescribableAt

/-- info: 'AdmissiblePrescribable.exists_srMap_SigmaSet_of_not_topPrescribableAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.exists_srMap_SigmaSet_of_not_topPrescribableAt

-- The regular embedding (Z/p)^a -> S_r (proved).
#check AdmissiblePrescribable.exists_regular_subgroup

/-- info: 'AdmissiblePrescribable.exists_regular_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.exists_regular_subgroup

-- A transitive subgroup has no fixed point on S(W_r^{D}).
#check AdmissiblePrescribable.exists_tupAct_ne_of_transitive

/-- info: 'AdmissiblePrescribable.exists_tupAct_ne_of_transitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.exists_tupAct_ne_of_transitive

-- Reduction to VolovikovInput: no S_r-map from an m-connected space to W_r^{D} \ 0.
#check AdmissiblePrescribable.not_isNConnected_of_map_Wne

/-- info: 'AdmissiblePrescribable.not_isNConnected_of_map_Wne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.not_isNConnected_of_map_Wne

-- Fidelity check: VolovikovInput holds for r prime (Dold's theorem).
#check AdmissiblePrescribable.volovikovInput_prime

/-- info: 'AdmissiblePrescribable.volovikovInput_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.volovikovInput_prime

-- Volovikov's theorem (= VolovikovInput), proved for all r, D.
#check AdmissiblePrescribable.Volovikov.volovikovInput

/-- info: 'AdmissiblePrescribable.Volovikov.volovikovInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Volovikov.volovikovInput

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

-- (OZ_{r,D}) from Volovikov's theorem, for every r and D.
#check AdmissiblePrescribable.ozaydinInput

/-- info: 'AdmissiblePrescribable.ozaydinInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.ozaydinInput

-- Theorem 1.3 for r a prime power, unconditional.
#check AdmissiblePrescribable.theorem_1_3_primePow

/-- info: 'AdmissiblePrescribable.theorem_1_3_primePow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_3_primePow

-- Theorem 1.3 with AKSInput r only.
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

-- Theorem 1.3 for the Bousfield–Kan model with AKSInput r only.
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

-- Özaydin cyclic: independence of the character slots of W_r^{⊕d}.
#check AdmissiblePrescribable.Cyclic.slotSum_eq_zero

/-- info: 'AdmissiblePrescribable.Cyclic.slotSum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Cyclic.slotSum_eq_zero

-- Özaydin cyclic: the pair value vanishes only at zero weights.
#check AdmissiblePrescribable.Cyclic.pval_eq_zero

/-- info: 'AdmissiblePrescribable.Cyclic.pval_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Cyclic.pval_eq_zero

-- Özaydin cyclic: assembly of the Z/r-map from slot values.
#check AdmissiblePrescribable.Cyclic.exists_map_of_slots

/-- info: 'AdmissiblePrescribable.Cyclic.exists_map_of_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Cyclic.exists_map_of_slots

-- Özaydin cyclic: tight block for r even, r ≥ 6.
#check AdmissiblePrescribable.Cyclic.exists_map_even

/-- info: 'AdmissiblePrescribable.Cyclic.exists_map_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Cyclic.exists_map_even

-- Özaydin cyclic: tight block for r = 4, d ≥ 3.
#check AdmissiblePrescribable.Cyclic.exists_map_four

/-- info: 'AdmissiblePrescribable.Cyclic.exists_map_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Cyclic.exists_map_four

-- Özaydin cyclic: tight block for r odd composite.
#check AdmissiblePrescribable.Cyclic.exists_map_odd

/-- info: 'AdmissiblePrescribable.Cyclic.exists_map_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Cyclic.exists_map_odd

-- (OZ^cyc_{r,d}) for every r and d.
#check AdmissiblePrescribable.ozaydinCyclicInput

/-- info: 'AdmissiblePrescribable.ozaydinCyclicInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.ozaydinCyclicInput

-- Theorem 9.8, unconditional.
#check AdmissiblePrescribable.theorem_9_8'

/-- info: 'AdmissiblePrescribable.theorem_9_8'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_9_8'

-- Volovikov A: character cover of S(W_r^{D}).
#check AdmissiblePrescribable.Volovikov.exists_character_cover

/-- info: 'AdmissiblePrescribable.Volovikov.exists_character_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Volovikov.exists_character_cover

-- Volovikov D1: cup with e is injective on H*(B(Z/p); F_p).
#check AdmissiblePrescribable.Volovikov.exists_injective_singularCup

/-- info: 'AdmissiblePrescribable.Volovikov.exists_injective_singularCup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Volovikov.exists_injective_singularCup

-- Volovikov D2: Kunneth step for elementary abelian p-groups.
#check AdmissiblePrescribable.Volovikov.injective_singularCup_classifyingSpaceMap

/-- info: 'AdmissiblePrescribable.Volovikov.injective_singularCup_classifyingSpaceMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Volovikov.injective_singularCup_classifyingSpaceMap

-- Volovikov B: products vanish on Borel constructions of covered spaces.
#check AdmissiblePrescribable.Volovikov.singularCohomologyMap_borelBaseProj_cupProd_eq_zero

/-- info: 'AdmissiblePrescribable.Volovikov.singularCohomologyMap_borelBaseProj_cupProd_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Volovikov.singularCohomologyMap_borelBaseProj_cupProd_eq_zero

-- Volovikov C: injectivity from connectivity.
#check AdmissiblePrescribable.Volovikov.injective_borelBaseProj_singularCohomologyMap_of_isNConnected

/-- info: 'AdmissiblePrescribable.Volovikov.injective_borelBaseProj_singularCohomologyMap_of_isNConnected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Volovikov.injective_borelBaseProj_singularCohomologyMap_of_isNConnected

-- Purity of the chessboard complex.
#check AdmissiblePrescribable.isPure_sigmaCx

/-- info: 'AdmissiblePrescribable.isPure_sigmaCx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.isPure_sigmaCx

-- Kozlov Thm 12.3(2) via PaperLib: shellable (k+1)-dim => k-connected.
#check AdmissiblePrescribable.isNConnected_of_isShellable

/-- info: 'AdmissiblePrescribable.isNConnected_of_isShellable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.isNConnected_of_isShellable

-- Theorem 8.4, connectivity (both models of Sigma), with VolovikovInput.
#check AdmissiblePrescribable.not_isNConnected_sigma

/-- info: 'AdmissiblePrescribable.not_isNConnected_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.not_isNConnected_sigma

-- Theorem 8.4, non-shellability, with VolovikovInput.
#check AdmissiblePrescribable.not_isShellable_sigmaCx

/-- info: 'AdmissiblePrescribable.not_isShellable_sigmaCx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.not_isShellable_sigmaCx

-- Theorem 8.4 (conditional on a counterexample), with VolovikovInput.
#check AdmissiblePrescribable.theorem_8_4

/-- info: 'AdmissiblePrescribable.theorem_8_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_8_4

-- Theorem 8.4 for r prime (conditional on a counterexample), no other hypothesis.
#check AdmissiblePrescribable.theorem_8_4_prime

/-- info: 'AdmissiblePrescribable.theorem_8_4_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_8_4_prime

-- Theorem 8.4 in the codimension-3 range, with MWInput and VolovikovInput.
#check AdmissiblePrescribable.theorem_8_4_codim3

/-- info: 'AdmissiblePrescribable.theorem_8_4_codim3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_8_4_codim3

-- Theorem 8.4 in the codimension-3 range for r prime, with MWInput.
#check AdmissiblePrescribable.theorem_8_4_codim3_prime

/-- info: 'AdmissiblePrescribable.theorem_8_4_codim3_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_8_4_codim3_prime

-- the action sign `blockSign` matches the paper's generator formula.
#check AdmissiblePrescribable.blockSign_swap

/-- info: 'AdmissiblePrescribable.blockSign_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.blockSign_swap

-- `blockSign` is a cocycle, so the twisted action on cells is an action.
#check AdmissiblePrescribable.blockSign_mul

/-- info: 'AdmissiblePrescribable.blockSign_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.blockSign_mul

-- the orbit cochains `c_μ` are equivariant.
#check AdmissiblePrescribable.isEquivariant_orbitCochain

/-- info: 'AdmissiblePrescribable.isEquivariant_orbitCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.isEquivariant_orbitCochain

-- inductive step of Cor. 5.2.
#check AdmissiblePrescribable.exists_cnorm_sub_orbitCochain_lt

/-- info: 'AdmissiblePrescribable.exists_cnorm_sub_orbitCochain_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.exists_cnorm_sub_orbitCochain_lt

-- the coboundary preserves equivariant cochains.
#check AdmissiblePrescribable.IsEquivariant.cobdry

/-- info: 'AdmissiblePrescribable.IsEquivariant.cobdry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.IsEquivariant.cobdry

-- `δ ∘ δ = 0`.
#check AdmissiblePrescribable.cobdry_cobdry

/-- info: 'AdmissiblePrescribable.cobdry_cobdry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.cobdry_cobdry

-- orientation change of the local intersection sign under permuting factors.
#check AdmissiblePrescribable.localSign_tupAct

/-- info: 'AdmissiblePrescribable.localSign_tupAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.localSign_tupAct

-- `φ_f` is an equivariant cochain.
#check AdmissiblePrescribable.isEquivariant_phi

/-- info: 'AdmissiblePrescribable.isEquivariant_phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.isEquivariant_phi

-- vanishing intersection number gives two coincidences of opposite signs.
#check AdmissiblePrescribable.IsGP.exists_opposite

/-- info: 'AdmissiblePrescribable.IsGP.exists_opposite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.IsGP.exists_opposite

-- Theorem 8.4 for every unbalanced tuple with sum (r-1)d, with VolovikovInput only.
#check AdmissiblePrescribable.theorem_8_4_unbalanced

/-- info: 'AdmissiblePrescribable.theorem_8_4_unbalanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_8_4_unbalanced

-- Theorem 8.4 for every unbalanced tuple with sum (r-1)d, r prime.
#check AdmissiblePrescribable.theorem_8_4_unbalanced_prime

/-- info: 'AdmissiblePrescribable.theorem_8_4_unbalanced_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_8_4_unbalanced_prime

-- Cor. 5.2 from Lemma 5.1 (FingerMove).
#check AdmissiblePrescribable.corollary_5_2

/-- info: 'AdmissiblePrescribable.corollary_5_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.corollary_5_2

-- Last step of Thm. 7.1 (<=): remove coincidences in pairs with Thm. 6.1 (GlobalDisjunction).
#check AdmissiblePrescribable.exists_noCoincidence_of_phi_eq_zero

/-- info: 'AdmissiblePrescribable.exists_noCoincidence_of_phi_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.exists_noCoincidence_of_phi_eq_zero

-- Remark after Thm. 7.1: d_i + d_j >= d + 2r - 4.
#check AdmissiblePrescribable.add_le_add_of_sum_eq

/-- info: 'AdmissiblePrescribable.add_le_add_of_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.add_le_add_of_sum_eq

-- Remark after Thm. 7.1: d >= 5 iff d_r >= 3.
#check AdmissiblePrescribable.five_le_iff_exists_three_le

/-- info: 'AdmissiblePrescribable.five_le_iff_exists_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.five_le_iff_exists_three_le

-- Remark after Thm. 7.1: no common superface.
#check AdmissiblePrescribable.not_subset_of_isExactCell

/-- info: 'AdmissiblePrescribable.not_subset_of_isExactCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.not_subset_of_isExactCell

-- Thm. 7.1 (1) => (2), with PLApproxInput only.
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

-- Lemma 5.1, Step 3: FingerMove from tom Dieck's difference cochain and the finger construction.
#check AdmissiblePrescribable.fingerMove_of_inputs

/-- info: 'AdmissiblePrescribable.fingerMove_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.fingerMove_of_inputs

-- Lemma 5.1, Steps 1-2: the finger construction (one transverse crossing of prescribed sign), from PLApproxInput.
#check AdmissiblePrescribable.fingerConstruction

/-- info: 'AdmissiblePrescribable.fingerConstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.fingerConstruction

-- Lemma 5.1 (FingerMove) from DifferenceCochainInput and PLApproxInput.
#check AdmissiblePrescribable.fingerMove_of_dc_pl

/-- info: 'AdmissiblePrescribable.fingerMove_of_dc_pl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.fingerMove_of_dc_pl

-- Thm. 6.1, counting form: GlobalDisjunction from the point-set statement.
#check AdmissiblePrescribable.globalDisjunction_of_stmt

/-- info: 'AdmissiblePrescribable.globalDisjunction_of_stmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.globalDisjunction_of_stmt

-- Thm. 6.1 (point form) from the PL inputs C1♭ (surgery of intersection), C4′ (extension) and
-- C5 (relative approximation in general position), all proved: `surgeryCone`, `gpExtendInput`,
-- `gpApproxRelInput`. The Whitney trick C2♭ and regular neighbourhoods C3(b) enter as theorems.
#check AdmissiblePrescribable.globalDisjunctionStmt_of_inputs

/-- info: 'AdmissiblePrescribable.globalDisjunctionStmt_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.globalDisjunctionStmt_of_inputs

-- Thm. 6.1 (counting form, GlobalDisjunction) from the same PL inputs.
#check AdmissiblePrescribable.globalDisjunction_of_inputs

/-- info: 'AdmissiblePrescribable.globalDisjunction_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.globalDisjunction_of_inputs

-- Strong general position (the paper's notion; needed for Thm. 6.1): no third sheet through a
-- top coincidence, and injective maps are strongly in general position.
#check AdmissiblePrescribable.IsStrongGP.eq_of_mem_interPts

/-- info: 'AdmissiblePrescribable.IsStrongGP.eq_of_mem_interPts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.IsStrongGP.eq_of_mem_interPts

#check AdmissiblePrescribable.isStrongGP_of_injOn

/-- info: 'AdmissiblePrescribable.isStrongGP_of_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.isStrongGP_of_injOn

-- Lemma 5.1, Step 3: delta c_mu = +-1 at an extension of mu.
#check AdmissiblePrescribable.cobdry_orbitCochain_extCell

/-- info: 'AdmissiblePrescribable.cobdry_orbitCochain_extCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.cobdry_orbitCochain_extCell

-- Lemma 5.1, Step 3: an equivariant cochain supported on the orbit of mu is a multiple of c_mu.
#check AdmissiblePrescribable.eq_smul_orbitCochain

/-- info: 'AdmissiblePrescribable.eq_smul_orbitCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.eq_smul_orbitCochain

-- Lemma 5.1, Step 3: extendable indices of a codimension-one cell have equal dimensions.
#check AdmissiblePrescribable.dims_eq_of_isExtendable

/-- info: 'AdmissiblePrescribable.dims_eq_of_isExtendable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.dims_eq_of_isExtendable

-- Lemma 5.1, Step 2 (b)-(c): the homotopy misses the diagonal off the orbit of mu.
#check AdmissiblePrescribable.homInterPts_eq_empty_of_support

/-- info: 'AdmissiblePrescribable.homInterPts_eq_empty_of_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.homInterPts_eq_empty_of_support

-- Lemma 5.1, Step 2 (b): disjoint cones for a codimension-one cell, without floor(d/2) <= d_1.
#check AdmissiblePrescribable.IsCell.disjoint_upCone_of_codim_one

/-- info: 'AdmissiblePrescribable.IsCell.disjoint_upCone_of_codim_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.IsCell.disjoint_upCone_of_codim_one

-- Remark after Thm. 6.1: disjoint cones for a top cell, without floor(d/2) <= d_1.
#check AdmissiblePrescribable.IsExactCell.disjoint_upCone

/-- info: 'AdmissiblePrescribable.IsExactCell.disjoint_upCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.IsExactCell.disjoint_upCone

-- Thm. 6.1: modifications supported over an open set keep general position and the outside coincidences.
#check AdmissiblePrescribable.isGP_of_localized

/-- info: 'AdmissiblePrescribable.isGP_of_localized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.isGP_of_localized

-- Thm. 6.1, Step 1, property (b): no coincidence over U(D) in the intermediate steps.
#check AdmissiblePrescribable.no_interPts_step

/-- info: 'AdmissiblePrescribable.no_interPts_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.no_interPts_step

-- Thm. 6.1, Step 2, property (b'): no coincidence over U(D) after the last step (d >= 5).
#check AdmissiblePrescribable.no_interPts_final

/-- info: 'AdmissiblePrescribable.no_interPts_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.no_interPts_final

-- Thm. 6.1, Step 1: SI(f) ∩ σ has codimension at least 2 in σ (strong general position).
#check AdmissiblePrescribable.IsStrongGP.dimLE_selfInt

/-- info: 'AdmissiblePrescribable.IsStrongGP.dimLE_selfInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.IsStrongGP.dimLE_selfInt

-- generic two-segment paths avoiding a codimension-2 set except at the endpoints.
#check AdmissiblePrescribable.exists_two_segment_avoiding

/-- info: 'AdmissiblePrescribable.exists_two_segment_avoiding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.exists_two_segment_avoiding

-- Thm. 6.1, Step 1: the paths θ₊ in relint σ avoiding SI(f) except at the endpoints.
#check AdmissiblePrescribable.IsStrongGP.exists_path_selfInt

/-- info: 'AdmissiblePrescribable.IsStrongGP.exists_path_selfInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.IsStrongGP.exists_path_selfInt

-- PLApproxInput without IsStrongGP: approximation by PL maps in general position (IsGP).
#check AdmissiblePrescribable.plApprox_isGP

/-- info: 'AdmissiblePrescribable.plApprox_isGP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.plApprox_isGP

-- PLApproxInput with IsStrongGP weakened to its m = 2 clause (pairwise strong general position).
#check AdmissiblePrescribable.plApprox_isGP_strongGP2

/-- info: 'AdmissiblePrescribable.plApprox_isGP_strongGP2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.plApprox_isGP_strongGP2

-- Core Lemma: transversality of open simplices on generic points, i.e. `TransverseInput d`
-- with `TransverseAt` unfolded. Proved (Dilworth truncation, witness matrix, semicontinuity).
#check AdmissiblePrescribable.CoreLemma.coreLemma_dense

/-- info: 'AdmissiblePrescribable.CoreLemma.coreLemma_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.CoreLemma.coreLemma_dense

-- ObstructionInput (O4): signed facet zeros of a generic affine map on a simplex cancel.
#check AdmissiblePrescribable.Obstruction.sum_facetSign

/-- info: 'AdmissiblePrescribable.Obstruction.sum_facetSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Obstruction.sum_facetSign

-- ObstructionInput (O7): `φ_f(σ)` on a top cell is the Brouwer degree of `(f xᵢ - f x_m)ᵢ`
-- in the edge-vector chart of the open cell.
#check AdmissiblePrescribable.Obstruction.brouwerDegree_eq_interNum

/--
info: 'AdmissiblePrescribable.Obstruction.brouwerDegree_eq_interNum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AdmissiblePrescribable.Obstruction.brouwerDegree_eq_interNum

-- ObstructionInput (O1): the Kuhn interpolation on `[0,1] × Δ_N^r` is a partition of unity,
-- local (carriers lie in the closed faces of the supports), and equivariant.
#check AdmissiblePrescribable.Obstruction.sum_Ψ
#check AdmissiblePrescribable.Obstruction.pt_blk_mem_face
#check AdmissiblePrescribable.Obstruction.Hint_tupAct

/-- info: 'AdmissiblePrescribable.Obstruction.Hint_tupAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Obstruction.Hint_tupAct

/-- info: 'AdmissiblePrescribable.Obstruction.pt_blk_mem_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Obstruction.pt_blk_mem_face
-- Lemma 5.1 and Thm. 6.1 from the bundle `Codim2Inputs` of codimension-2 inputs (all proved).
#check AdmissiblePrescribable.Codim2Inputs.globalDisjunction

/-- info: 'AdmissiblePrescribable.Codim2Inputs.globalDisjunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Codim2Inputs.globalDisjunction

#check AdmissiblePrescribable.Codim2Inputs.fingerMove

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

/-- info: 'AdmissiblePrescribable.not_topAPConjecture_of_codim2_3_20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.not_topAPConjecture_of_codim2_3_20

#check AdmissiblePrescribable.not_topAPConjecture_of_codim2_AKS_6_18

/--
info: 'AdmissiblePrescribable.not_topAPConjecture_of_codim2_AKS_6_18' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AdmissiblePrescribable.not_topAPConjecture_of_codim2_AKS_6_18

-- Theorem 6.1 in codimension ≥ 3 is a case of `GlobalDisjunctionStmt`, and gives
-- Theorem 1.4 (b) for `dᵢ ≤ d - 3`.
#check AdmissiblePrescribable.GlobalDisjunctionStmt.codim3

/-- info: 'AdmissiblePrescribable.GlobalDisjunctionStmt.codim3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.GlobalDisjunctionStmt.codim3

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

-- `ObstructionInput`, proved: the obstruction cocycle of a map in general position is an
-- equivariant coboundary if `Π` has an `𝔖_r`-map to `S(W_r^{⊕d})`.
#check AdmissiblePrescribable.obstructionInput

/-- info: 'AdmissiblePrescribable.obstructionInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.obstructionInput

-- ObstructionInput (O6, O7b): the facet zero counts are equivariant; `φ_f = δ c` from a good homotopy.
#check AdmissiblePrescribable.Obstruction.cz_tupAct
#check AdmissiblePrescribable.Obstruction.isEqCoboundary_phi_of_isGoodH

/--
info: 'AdmissiblePrescribable.Obstruction.isEqCoboundary_phi_of_isGoodH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AdmissiblePrescribable.Obstruction.isEqCoboundary_phi_of_isGoodH

-- ObstructionInput (O2, O3): generic symmetrized values, regular zeros of the interpolation, a good homotopy.
#check AdmissiblePrescribable.Obstruction.exists_generic
#check AdmissiblePrescribable.Obstruction.isRegZ_Hint
#check AdmissiblePrescribable.Obstruction.exists_isGoodH

/-- info: 'AdmissiblePrescribable.Obstruction.exists_isGoodH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Obstruction.exists_isGoodH

-- ObstructionInput (O2, general form): generic equivariant PL approximation of a continuous equivariant
-- homotopy on `[0,1] × Π`; regular zeros at time 1 on the top cells.
#check AdmissiblePrescribable.Obstruction.isRegZ_G1

/-- info: 'AdmissiblePrescribable.Obstruction.exists_genericApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Obstruction.exists_genericApprox

-- `DifferenceCochainInput`, proved (tom Dieck II.3.14, crossing form): the difference cochain
-- of a homotopy between general-position maps, as a signed crossing count on `I × τ`.
#check AdmissiblePrescribable.differenceCochainInput

/-- info: 'AdmissiblePrescribable.differenceCochainInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.differenceCochainInput

-- `DifferenceCochainInput`: the reduction to a generic PL approximation of equivariant homotopies, and that approximation.
#check AdmissiblePrescribable.DiffCochain.differenceCochainInput_of_eqHomApprox
#check AdmissiblePrescribable.DiffCochain.eqHomApprox

/--
info: 'AdmissiblePrescribable.DiffCochain.differenceCochainInput_of_eqHomApprox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AdmissiblePrescribable.DiffCochain.differenceCochainInput_of_eqHomApprox

/-- info: 'AdmissiblePrescribable.DiffCochain.eqHomApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.DiffCochain.eqHomApprox

-- Lemma 5.1 from `PLApproxInput` alone; `Codim2Inputs` without `DifferenceCochainInput`.
#check AdmissiblePrescribable.fingerMove_of_pl
#check AdmissiblePrescribable.Codim2Inputs.of_noDC

/-- info: 'AdmissiblePrescribable.fingerMove_of_pl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.fingerMove_of_pl

/-- info: 'AdmissiblePrescribable.Codim2Inputs.of_noDC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Codim2Inputs.of_noDC

-- `Codim2Inputs` from `PLApproxInput` and the PL inputs of Thm. 6.1 (`ObstructionInput` and
-- `DifferenceCochainInput` are theorems); Theorems 7.1 and 1.6 (b) from these inputs only.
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

-- `PLApproxInput` from the Core Lemma `TransverseInput` (proved below: `transverseInput`);
-- Lemma 5.1, Theorems 7.1 and 1.6 (b) from it (and the PL inputs of Thm. 6.1).
#check AdmissiblePrescribable.plApprox_of_transverse
#check AdmissiblePrescribable.PLApprox.isStrongGP_interp
#check AdmissiblePrescribable.fingerMove_of_transverse
#check AdmissiblePrescribable.Codim2Inputs.of_transverse
#check AdmissiblePrescribable.theorem_7_1_transverse
#check AdmissiblePrescribable.theorem_1_6_b_transverse

/-- info: 'AdmissiblePrescribable.plApprox_of_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.plApprox_of_transverse

/-- info: 'AdmissiblePrescribable.PLApprox.isStrongGP_interp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.PLApprox.isStrongGP_interp

/-- info: 'AdmissiblePrescribable.fingerMove_of_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.fingerMove_of_transverse

/-- info: 'AdmissiblePrescribable.Codim2Inputs.of_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Codim2Inputs.of_transverse

/-- info: 'AdmissiblePrescribable.theorem_7_1_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_7_1_transverse

/-- info: 'AdmissiblePrescribable.theorem_1_6_b_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_6_b_transverse

-- The Core Lemma; `PLApproxInput` is a theorem; Lemma 5.1 unconditional; `Codim2Inputs`,
-- Theorems 7.1 and 1.6 (b) from the PL inputs of Thm. 6.1 only.
#check AdmissiblePrescribable.transverseInput
#check AdmissiblePrescribable.plApproxInput
#check AdmissiblePrescribable.fingerMove_unconditional
#check AdmissiblePrescribable.Codim2Inputs.of_C
#check AdmissiblePrescribable.theorem_7_1_C
#check AdmissiblePrescribable.theorem_1_6_b_C

/-- info: 'AdmissiblePrescribable.transverseInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.transverseInput

/-- info: 'AdmissiblePrescribable.plApproxInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.plApproxInput

/-- info: 'AdmissiblePrescribable.fingerMove_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.fingerMove_unconditional

/-- info: 'AdmissiblePrescribable.Codim2Inputs.of_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Codim2Inputs.of_C

/-- info: 'AdmissiblePrescribable.theorem_7_1_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_7_1_C

/-- info: 'AdmissiblePrescribable.theorem_1_6_b_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_6_b_C
-- (AKS) proved: `AKSInput r` for every `r`, and the results with it discharged, among them
-- Theorem 1.3 with no hypotheses.
#check AdmissiblePrescribable.AKS.aksInput
#check AdmissiblePrescribable.AKS.aksInput_six
#check AdmissiblePrescribable.AKS.exists_equivariant_of_nullhomotopic
#check AdmissiblePrescribable.AKS.aks_of_steps
#check AdmissiblePrescribable.AKS.exists_binom_comb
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

/-- info: 'AdmissiblePrescribable.AKS.aksInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.AKS.aksInput

/-- info: 'AdmissiblePrescribable.AKS.aksInput_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.AKS.aksInput_six

/--
info: 'AdmissiblePrescribable.AKS.exists_equivariant_of_nullhomotopic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AdmissiblePrescribable.AKS.exists_equivariant_of_nullhomotopic

/-- info: 'AdmissiblePrescribable.AKS.aks_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.AKS.aks_of_steps

/-- info: 'AdmissiblePrescribable.AKS.exists_binom_comb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.AKS.exists_binom_comb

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

-- C3(b) (regular neighbourhoods) for the cone disks of Thm. 6.1, proved.
#check AdmissiblePrescribable.regNbhdConeInput

/-- info: 'AdmissiblePrescribable.regNbhdConeInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.regNbhdConeInput

/-- info: 'AdmissiblePrescribable.RegNbhd.sublevelBalls_of_isPLBallIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.RegNbhd.sublevelBalls_of_isPLBallIn

/-- info: 'AdmissiblePrescribable.RegNbhd.exists_coneDisk_fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.RegNbhd.exists_coneDisk_fn
-- The relative Core Lemma, PL-free. Theorem 1 (relative bound R-BGM≤, via
-- Dilworth truncation, Rado's theorem for subspaces and a generic witness) and Theorem 2 (RCL:
-- transversality of carriers with fixed heads and generic tails, from (Disj) and (GP-fix)).
#check AdmissiblePrescribable.RelCore.relBound
#check AdmissiblePrescribable.RelCore.relCore

/-- info: 'AdmissiblePrescribable.RelCore.relBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.RelCore.relBound

/-- info: 'AdmissiblePrescribable.RelCore.relCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.RelCore.relCore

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
-- C5 (`GPApproxRelInput`) proved from the relative Core Lemma (`PLGen/`):
-- triangulation of the cells along `A` and the pieces of `h`, two centroid subdivisions, generic
-- vertex values outside `A`.
#check AdmissiblePrescribable.gpApproxRelInput
#check AdmissiblePrescribable.Codim2Inputs.of_C124
#check AdmissiblePrescribable.theorem_7_1_C124
#check AdmissiblePrescribable.theorem_1_6_b_C124

/-- info: 'AdmissiblePrescribable.gpApproxRelInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.gpApproxRelInput

/-- info: 'AdmissiblePrescribable.Codim2Inputs.of_C124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.Codim2Inputs.of_C124

/-- info: 'AdmissiblePrescribable.theorem_7_1_C124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_7_1_C124

/-- info: 'AdmissiblePrescribable.theorem_1_6_b_C124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.theorem_1_6_b_C124

-- C4′ (`GPExtendInput`) proved from the relative Core Lemma (`PLGen/C4.lean`):
-- interpolation in the cube coordinates of the ball chart, the RCL at minimal points of the
-- deduplicated carrier family (fixed carriers may repeat and degenerate; (GP-fix) from
-- `fixed_block_bound_gen`).
#check AdmissiblePrescribable.gpExtendInput
#check AdmissiblePrescribable.Codim2Inputs.of_C12
#check AdmissiblePrescribable.theorem_7_1_C12
#check AdmissiblePrescribable.theorem_1_6_b_C12
#check AdmissiblePrescribable.theorem_4_3_eq_C12
#check AdmissiblePrescribable.theorem_1_6_a_eq_C12
#check AdmissiblePrescribable.theorem_4_2_eq_C12
#check AdmissiblePrescribable.theorem_1_4_a_eq_C12
#check AdmissiblePrescribable.theorem_1_2_ii_a_eq_C12

/-- info: 'AdmissiblePrescribable.RelCore.relCore_at_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.RelCore.relCore_at_gen

/-- info: 'AdmissiblePrescribable.PLGen.fixed_block_bound_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.PLGen.fixed_block_bound_gen

/-- info: 'AdmissiblePrescribable.gpExtendInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.gpExtendInput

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

-- C2♭ (the Whitney trick in the form the last step of Thm. 6.1 uses), proved.
#check AdmissiblePrescribable.whitneyCone

/-- info: 'AdmissiblePrescribable.whitneyCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.whitneyCone
-- Theorem C (not in the paper): Thm. 4.2
-- without MWInput and the range, and the "d̂ not admissible" disjunct of Thms. 1.4 (a), 1.2 (ii.a)
-- without MWInput, AKSInput and the range (`Results/TheoremC.lean`).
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

-- The surgery of a middle step of Thm. 6.1 from C1♭, and the use-site adapter (C5).
#check AdmissiblePrescribable.DisjData.StepPre.exists_surg
#check AdmissiblePrescribable.DisjData.StepPre.exists_adapt

/-- info: 'AdmissiblePrescribable.DisjData.StepPre.exists_surg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.DisjData.StepPre.exists_surg

/-- info: 'AdmissiblePrescribable.DisjData.StepPre.exists_adapt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.DisjData.StepPre.exists_adapt

-- C1♭ (surgery of intersection in the form the middle steps of Thm. 6.1 use), proved.
#check AdmissiblePrescribable.surgeryCone

/-- info: 'AdmissiblePrescribable.surgeryCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmissiblePrescribable.surgeryCone
