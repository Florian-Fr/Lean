import TverbergCounterexamples

/-! # Axiom audit

Prints the statements of the results of arXiv:1502.00947 and checks that every one of them depends
on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit.lean`.

To read the statements one needs `TverbergCounterexamples/Defs.lean` (`deletedProduct`,
`TopTverberg`), `TopComb.IsAlmostEmb` and `TopComb.TopTverbergConjecture` in the library
(`../../lib/TopComb/Tverberg/AlmostEmbedding.lean`, `Tverberg/Tverberg.lean`), and, also in the
library (namespace `TopComb`), `TopComb/Basic/Defs.lean` (`tupAct`, `IsSrMap`, `SW`,
`Simplex`) and `TopComb/Prescribable/Defs.lean` (`Cx`, `face`, `DisjFaces`, `ImagesMeet`,
`TopPrescribable`). -/

-- The paper's notions and their translations (`TverbergCounterexamples/Defs.lean`).
#check TverbergCounterexamples.deletedProduct
#check TverbergCounterexamples.PiK_eq_deletedProduct
#check TverbergCounterexamples.noCoincidence_iff
#check TverbergCounterexamples.TopTverberg
#check TverbergCounterexamples.topTverbergConjecture_iff
#check TverbergCounterexamples.topTverberg_iff_not_exists_isAlmostEmb

-- The results (`TverbergCounterexamples/Results.lean`), numbered as in the paper.
#check TverbergCounterexamples.theorem_1
#check TverbergCounterexamples.corollary_3
#check TverbergCounterexamples.corollary_3_of_two_le
#check TverbergCounterexamples.not_topPrescribable
#check TverbergCounterexamples.theorem_4
#check TverbergCounterexamples.theorem_4_not_topTverberg
#check TverbergCounterexamples.remark_1
#check TverbergCounterexamples.remark_2
#check TverbergCounterexamples.remark_2_not_topTverberg
#check TverbergCounterexamples.remark_3
#check TverbergCounterexamples.remark_3_least
#check TverbergCounterexamples.not_topTverbergConjecture
#check TverbergCounterexamples.topTverberg_of_isPrimePow

-- Axioms of the results.

/-- info: 'TverbergCounterexamples.theorem_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.theorem_1

/-- info: 'TverbergCounterexamples.corollary_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.corollary_3

/-- info: 'TverbergCounterexamples.corollary_3_of_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.corollary_3_of_two_le

/-- info: 'TverbergCounterexamples.not_topPrescribable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.not_topPrescribable

/-- info: 'TverbergCounterexamples.theorem_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.theorem_4

/-- info: 'TverbergCounterexamples.theorem_4_not_topTverberg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.theorem_4_not_topTverberg

/-- info: 'TverbergCounterexamples.remark_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.remark_1

/-- info: 'TverbergCounterexamples.remark_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.remark_2

/-- info: 'TverbergCounterexamples.remark_2_not_topTverberg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.remark_2_not_topTverberg

/-- info: 'TverbergCounterexamples.remark_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.remark_3

/-- info: 'TverbergCounterexamples.remark_3_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.remark_3_least

/-- info: 'TverbergCounterexamples.not_topTverbergConjecture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.not_topTverbergConjecture

/-- info: 'TverbergCounterexamples.topTverberg_of_isPrimePow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.topTverberg_of_isPrimePow

/-! ## Beyond the paper: later strengthenings of the counterexample

`TverbergCounterexamples/Counterexample.lean` (the deleted-product criterion MW14 Thm 7 and
Avvakumov–Mabillard–Skopenkov–Wagner, arXiv:1511.03501, Thm 1.3 (a)),
`TverbergCounterexamples/AKS.lean` (Avvakumov–Karasev–Skopenkov, arXiv:1908.08731) and
`TverbergCounterexamples/IntegerAlmostEmbedding.lean` (AMSW Thm 1.5). -/

-- AMSW Thm 1.3 (a); conditional on 2612.02152's C1, C2, C4′, C5 (explicit hypothesis).
#check TverbergCounterexamples.amsw_almost_embedding_of_inputs

/-- info: 'TverbergCounterexamples.amsw_almost_embedding_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.amsw_almost_embedding_of_inputs

-- Counterexamples to topological Tverberg, r not a prime power, d ≥ 2r+1; conditional on C1, C2, C4′, C5 at 2r (explicit).
#check TverbergCounterexamples.exists_isAlmostEmb_of_not_isPrimePow_of_inputs

/-- info: 'TverbergCounterexamples.exists_isAlmostEmb_of_not_isPrimePow_of_inputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.exists_isAlmostEmb_of_not_isPrimePow_of_inputs

-- The topological Tverberg conjecture fails (r = 6, d = 13); conditional on C1, C2, C4′, C5 at 12 (instance argument).
#check TverbergCounterexamples.not_topTverbergConjecture_of_codimTwoPL

/-- info: 'TverbergCounterexamples.not_topTverbergConjecture_of_codimTwoPL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.not_topTverbergConjecture_of_codimTwoPL

-- MW14 Thm 7 (deleted product criterion, w = 0, codim ≥ 3); conditional on C1, C2, C4′, C5 (explicit).
#check TverbergCounterexamples.mw14_deleted_product_criterion_of_inputs

/-- info: 'TverbergCounterexamples.mw14_deleted_product_criterion_of_inputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.mw14_deleted_product_criterion_of_inputs

-- AKS19 (with the library's TopComb.mwPosInput) and AMSW Thm 1.5.

-- r not a prime power, (r+1)k+3 ≤ rD: maps to ℝ^D without r-fold coincidences on ≤ k-faces; unconditional.
#check TverbergCounterexamples.exists_noCoincidence_of_range

/-- info: 'TverbergCounterexamples.exists_noCoincidence_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.exists_noCoincidence_of_range

-- AKS19 Thm 1.4; unconditional.
#check TverbergCounterexamples.aks_almost_embedding

/-- info: 'TverbergCounterexamples.aks_almost_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.aks_almost_embedding

-- AKS19 Thm 1.1 (stronger counterexamples to topological Tverberg); unconditional.
#check TverbergCounterexamples.aks_stronger_counterexample

/-- info: 'TverbergCounterexamples.aks_stronger_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.aks_stronger_counterexample

-- AKS19 Cor 1.3 (a).
#check TverbergCounterexamples.aks_cor_a

/-- info: 'TverbergCounterexamples.aks_cor_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.aks_cor_a

-- AKS19 Cor 1.3 (b).
#check TverbergCounterexamples.aks_cor_b

/-- info: 'TverbergCounterexamples.aks_cor_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.aks_cor_b

-- AKS19 instance Δ₂₈₀ → ℝ⁵⁴ (r = 6).
#check TverbergCounterexamples.aks_six_fiftyfour

/-- info: 'TverbergCounterexamples.aks_six_fiftyfour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.aks_six_fiftyfour

-- AMSW Thm 1.5 (ℤ-almost embedding ⇒ almost embedding); conditional on C1, C2, C4′, C5.
#check TverbergCounterexamples.amsw_almost_embedding_of_integer

/-- info: 'TverbergCounterexamples.amsw_almost_embedding_of_integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.amsw_almost_embedding_of_integer

-- C1 is proved in 2612.02152 (`surgeryCone`): the `CodimTwoPL` instance, and
-- `MWInput r d` for all `r`, `d` from the open statements.

#check TverbergCounterexamples.codimTwoPL

/-- info: 'TverbergCounterexamples.codimTwoPL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.codimTwoPL

-- Background statements: the affine case, d = 1, Volovikov–Sarkaria, Özaydin's Lemma 2.1,
-- Matoušek's Lemma 6.2.2.
#check TverbergCounterexamples.topTverberg_affine

/-- info: 'TverbergCounterexamples.topTverberg_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.topTverberg_affine

#check TverbergCounterexamples.topTverberg_one

/-- info: 'TverbergCounterexamples.topTverberg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.topTverberg_one

#check TverbergCounterexamples.volovikov_sarkaria

/-- info: 'TverbergCounterexamples.volovikov_sarkaria' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.volovikov_sarkaria

#check TverbergCounterexamples.not_corollary_3_of_isPrimePow

/-- info: 'TverbergCounterexamples.not_corollary_3_of_isPrimePow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.not_corollary_3_of_isPrimePow

#check TverbergCounterexamples.ozaydin_fixed_point

/-- info: 'TverbergCounterexamples.ozaydin_fixed_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.ozaydin_fixed_point

#check TverbergCounterexamples.matousek_equivariant_map

/-- info: 'TverbergCounterexamples.matousek_equivariant_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.matousek_equivariant_map

#check TverbergCounterexamples.matousek_equivariant_map_cw

/-- info: 'TverbergCounterexamples.matousek_equivariant_map_cw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TverbergCounterexamples.matousek_equivariant_map_cw

/-- The counterexample to the topological Tverberg conjecture is unconditional. -/
example : ¬ TopComb.TopTverbergConjecture :=
  TverbergCounterexamples.not_topTverbergConjecture_of_codimTwoPL

-- The `[CodimTwoPL]` main forms (the instance `codimTwoPL` is guarded above).

#check TverbergCounterexamples.amsw_almost_embedding
/--
info: 'TverbergCounterexamples.amsw_almost_embedding' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TverbergCounterexamples.amsw_almost_embedding

#check TverbergCounterexamples.exists_isAlmostEmb_of_not_isPrimePow
/--
info: 'TverbergCounterexamples.exists_isAlmostEmb_of_not_isPrimePow' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TverbergCounterexamples.exists_isAlmostEmb_of_not_isPrimePow

#check TverbergCounterexamples.mw14_deleted_product_criterion
/--
info: 'TverbergCounterexamples.mw14_deleted_product_criterion' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TverbergCounterexamples.mw14_deleted_product_criterion
