import TopComb.NumberTheory.ThreePrimeWindows.DenseThreeSum

/-! # Axiom audit of the library: robust Freiman `3k - 4` theorem and the bounded case

Sources: X. Shao, M. W. Xu, *A robust version of Freiman's `3k - 4` theorem and applications*,
arXiv:1711.11060 (Propositions 2.2 and 3.1, Theorem 1.1); K. Matomäki, J. Maynard, X. Shao,
*Vinogradov's theorem with almost equal summands*, arXiv:1610.02017 (Propositions 3.2 and 3.3,
here with the threshold `α > 2/(3 + θ)` in place of `1/3`). Each result is checked to depend on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run
with `lake env lean -DwarningAsError=true Audit/ThreePrimeWindowsBoundedCase.lean`. The file imports
only the modules of the results it checks, not the root `TopComb`. -/

-- Shao–Xu, Proposition 3.1 (robust Kneser-type bound in abelian groups).
#check TopComb.NumberTheory.ThreePrimeWindows.goldenRatio_mul_card_sub_lt_card_restrictedSum

/-- info: 'TopComb.NumberTheory.ThreePrimeWindows.goldenRatio_mul_card_sub_lt_card_restrictedSum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.goldenRatio_mul_card_sub_lt_card_restrictedSum

-- Shao–Xu, Proposition 2.2 (normalized sets in [0, ℓ]).
#check TopComb.NumberTheory.ThreePrimeWindows.card_restrictedSum_ge_of_subset_Icc

/-- info: 'TopComb.NumberTheory.ThreePrimeWindows.card_restrictedSum_ge_of_subset_Icc' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.card_restrictedSum_ge_of_subset_Icc

-- Shao–Xu, Proposition 2.2 for arbitrary finite sets of integers.
#check TopComb.NumberTheory.ThreePrimeWindows.exists_arithProg_card_restrictedSum_ge

/-- info: 'TopComb.NumberTheory.ThreePrimeWindows.exists_arithProg_card_restrictedSum_ge' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.exists_arithProg_card_restrictedSum_ge

-- Shao–Xu, Theorem 1.1 (robust Freiman 3k - 4 theorem).
#check TopComb.NumberTheory.ThreePrimeWindows.robust_freiman

/-- info: 'TopComb.NumberTheory.ThreePrimeWindows.robust_freiman' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.robust_freiman

-- Prop 3.3′, core: popular sums of sets dense on blocks.
#check TopComb.NumberTheory.ThreePrimeWindows.card_popularSums_ge_of_blocks

/-- info: 'TopComb.NumberTheory.ThreePrimeWindows.card_popularSums_ge_of_blocks' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.card_popularSums_ge_of_blocks

-- Prop 3.3′ for every threshold α > 2/(3 + θ).
#check TopComb.NumberTheory.ThreePrimeWindows.card_popularSums_ge_of_lt

/-- info: 'TopComb.NumberTheory.ThreePrimeWindows.card_popularSums_ge_of_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.card_popularSums_ge_of_lt

-- Prop 3.3′ at α = 23/50.
#check TopComb.NumberTheory.ThreePrimeWindows.card_popularSums_ge

/-- info: 'TopComb.NumberTheory.ThreePrimeWindows.card_popularSums_ge' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.card_popularSums_ge

-- Prop 3.2′ (bounded case) for every threshold α > 2/(3 + θ).
#check TopComb.NumberTheory.ThreePrimeWindows.conv3_ge_dense_of_lt

/-- info: 'TopComb.NumberTheory.ThreePrimeWindows.conv3_ge_dense_of_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.conv3_ge_dense_of_lt

-- Prop 3.2′ at α = 23/50.
#check TopComb.NumberTheory.ThreePrimeWindows.conv3_ge_dense

/-- info: 'TopComb.NumberTheory.ThreePrimeWindows.conv3_ge_dense' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.conv3_ge_dense
