import TopComb.ColoredTverberg.EqualCoefficientsSigns
import TopComb.Tverberg.PlusMinus.AlgebraicallyIndependent

/-! # Axiom audit of the library: Tverberg plus minus for algebraically independent points

Source: I. Bárány, P. Soberón, *Tverberg plus minus*, arXiv:1612.05630. Each result is checked to
depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/TverbergPlusMinusSigns.lean`. The
file imports only the modules of the results it checks, not the root `TopComb`. -/

-- Theorem 1.2, a prescribed number of negative coefficients.
#check TopComb.PlusMinus.exists_partition_card_neg_eq

/-- info: 'TopComb.PlusMinus.exists_partition_card_neg_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusMinus.exists_partition_card_neg_eq

-- Theorem 1.3, a prescribed small set of negative coefficients.
#check TopComb.PlusMinus.exists_partition_neg_iff_mem

/-- info: 'TopComb.PlusMinus.exists_partition_neg_iff_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusMinus.exists_partition_neg_iff_mem

-- Proposition 1.1, the unique common affine combination.
#check TopComb.PlusMinus.existsUnique_isCommonAffineCombination

/-- info: 'TopComb.PlusMinus.existsUnique_isCommonAffineCombination' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusMinus.existsUnique_isCommonAffineCombination

-- Proposition 1.1, the affine hulls have exactly one common point.
#check TopComb.PlusMinus.exists_iInter_affineSpan_eq_singleton

/-- info: 'TopComb.PlusMinus.exists_iInter_affineSpan_eq_singleton' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusMinus.exists_iInter_affineSpan_eq_singleton

-- Proposition 1.1, the case of fewer points.
#check TopComb.PlusMinus.iInter_affineSpan_eq_empty

/-- info: 'TopComb.PlusMinus.iInter_affineSpan_eq_empty' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusMinus.iInter_affineSpan_eq_empty

-- Theorem 3.1, a prescribed set of negative coefficients or its complement.
#check TopComb.PlusMinus.exists_partition_neg_iff_mem_or

/-- info: 'TopComb.PlusMinus.exists_partition_neg_iff_mem_or' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusMinus.exists_partition_neg_iff_mem_or

-- Corollary 3.1, half of the coefficients are negative.
#check TopComb.PlusMinus.exists_partition_card_neg_eq_half

/-- info: 'TopComb.PlusMinus.exists_partition_card_neg_eq_half' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusMinus.exists_partition_card_neg_eq_half

-- Theorem 4.1, colored partitions with equal coefficients.
#check TopComb.exists_equal_coefficients_signs

/-- info: 'TopComb.exists_equal_coefficients_signs' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equal_coefficients_signs

-- All coefficients are nonzero.
#check TopComb.PlusMinus.IsCommonAffineCombination.ne_zero

/-- info: 'TopComb.PlusMinus.IsCommonAffineCombination.ne_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusMinus.IsCommonAffineCombination.ne_zero

-- The bound for the number of the negative coefficients.
#check TopComb.PlusMinus.IsCommonAffineCombination.card_neg_add_le

/-- info: 'TopComb.PlusMinus.IsCommonAffineCombination.card_neg_add_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusMinus.IsCommonAffineCombination.card_neg_add_le

-- Partitions with prescribed weak signs for arbitrary points.
#check TopComb.PlusMinus.exists_signed_partition

/-- info: 'TopComb.PlusMinus.exists_signed_partition' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusMinus.exists_signed_partition

-- Matrices with polynomial entries at an algebraically independent point.
#check TopComb.eq_zero_of_algebraicIndependent

/-- info: 'TopComb.eq_zero_of_algebraicIndependent' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_algebraicIndependent
