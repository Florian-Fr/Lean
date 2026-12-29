import TopComb.Combinatorics.SunflowerBoundedVCDimension

/-! # Axiom audit of the library: Sunflowers in families of bounded VC dimension

Source: G. Ge, J. Wang, Z. Xu, X. Zhao, *Bounded VC-dimension implies the Erdős–Rado sunflower
conjecture*, arXiv:2609.18995. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/SunflowersBoundedVCDimension.lean`. The file imports only the modules of
the results it checks, not the root `TopComb`. -/

-- Theorem 1.1, bounded families, the bound with a sum.
#check TopComb.card_le_sum_pow_of_sunflowerFree_of_vcDim_le

/-- info: 'TopComb.card_le_sum_pow_of_sunflowerFree_of_vcDim_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_sum_pow_of_sunflowerFree_of_vcDim_le

-- Theorem 1.1, bounded families, the bound without a sum.
#check TopComb.card_lt_two_mul_pow_of_sunflowerFree_of_vcDim_le

/-- info: 'TopComb.card_lt_two_mul_pow_of_sunflowerFree_of_vcDim_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_lt_two_mul_pow_of_sunflowerFree_of_vcDim_le

-- Theorem 1.1, uniform families.
#check TopComb.exists_isSunflower_of_vcDim_le

/-- info: 'TopComb.exists_isSunflower_of_vcDim_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isSunflower_of_vcDim_le

-- Uniform families without sunflowers.
#check TopComb.card_le_pow_of_sunflowerFree_of_vcDim_le

/-- info: 'TopComb.card_le_pow_of_sunflowerFree_of_vcDim_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_pow_of_sunflowerFree_of_vcDim_le

-- Lemma 2.3.
#check TopComb.IsSpread.sum_frequency_le

/-- info: 'TopComb.IsSpread.sum_frequency_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSpread.sum_frequency_le

-- Lemma 2.4.
#check TopComb.IsSpread.sum_frequency_sq_lt

/-- info: 'TopComb.IsSpread.sum_frequency_sq_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSpread.sum_frequency_sq_lt

-- Lemma 2.6.
#check TopComb.IsSpread.exists_pairwiseDisjoint

/-- info: 'TopComb.IsSpread.exists_pairwiseDisjoint' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSpread.exists_pairwiseDisjoint

-- Lemma 2.7.
#check TopComb.exists_isSpread_familyLink

/-- info: 'TopComb.exists_isSpread_familyLink' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isSpread_familyLink

-- The VC dimension of a link.
#check TopComb.vcDim_familyLink_le

/-- info: 'TopComb.vcDim_familyLink_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vcDim_familyLink_le

-- A form of the theorem of Turán.
#check TopComb.sq_card_le_cliqueNum_mul

/-- info: 'TopComb.sq_card_le_cliqueNum_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sq_card_le_cliqueNum_mul
