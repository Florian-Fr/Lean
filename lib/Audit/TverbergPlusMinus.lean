import TopComb.Tverberg.PlusMinus.Analogues
import TopComb.Tverberg.PlusMinus.GeneralPosition

/-! # Axiom audit of the library: plus minus analogues of affine Tverberg-type theorems

Source: P. V. M. Blagojević, G. M. Ziegler, *Plus minus analogues for affine Tverberg type results*,
arXiv:1905.07715. Each result is checked to depend on no axioms beyond `propext`, `Classical.choice`
and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/TverbergPlusMinus.lean`. The file imports only the modules of the results it checks, not the
root `TopComb`. -/

-- Section 2: the transfer theorem for properties of the faces and the coefficients.
#check TopComb.exists_isPlusMinusPartition_of_weights

/-- info: 'TopComb.exists_isPlusMinusPartition_of_weights' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isPlusMinusPartition_of_weights

-- Section 2: the transfer theorem for properties of the faces.
#check TopComb.exists_isPlusMinusPartition

/-- info: 'TopComb.exists_isPlusMinusPartition' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isPlusMinusPartition

-- Section 2: the transfer theorem for affine maps of simplices.
#check TopComb.exists_isPlusMinusPartition_of_imagesMeet

/-- info: 'TopComb.exists_isPlusMinusPartition_of_imagesMeet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isPlusMinusPartition_of_imagesMeet

-- Theorem 1.1: the Tverberg plus minus theorem.
#check TopComb.tverberg_plus_minus

/-- info: 'TopComb.tverberg_plus_minus' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tverberg_plus_minus

-- Theorem 1.2: the plus minus optimal colored Tverberg theorem.
#check TopComb.optimal_colored_tverberg_plus_minus

/-- info: 'TopComb.optimal_colored_tverberg_plus_minus' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.optimal_colored_tverberg_plus_minus

-- Corollary 1.3: at most one vertex of each face in `μ`.
#check TopComb.tverberg_plus_minus_card_inter_le_one

/-- info: 'TopComb.tverberg_plus_minus_card_inter_le_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tverberg_plus_minus_card_inter_le_one

-- Introduction: the generalized van Kampen–Flores theorem.
#check TopComb.van_kampen_flores_plus_minus

/-- info: 'TopComb.van_kampen_flores_plus_minus' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.van_kampen_flores_plus_minus

-- Introduction: the balanced admissible-prescribable theorem.
#check TopComb.balanced_plus_minus

/-- info: 'TopComb.balanced_plus_minus' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balanced_plus_minus

-- The balanced admissible-prescribable theorem for continuous maps.
#check TopComb.topPrescribableAt_of_balanced

/-- info: 'TopComb.topPrescribableAt_of_balanced' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topPrescribableAt_of_balanced

-- Introduction: the weak colored Tverberg theorem.
#check TopComb.weak_colored_tverberg_plus_minus

/-- info: 'TopComb.weak_colored_tverberg_plus_minus' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weak_colored_tverberg_plus_minus

-- The same for `d + 1` classes of at least `2r - 2` vertices.
#check TopComb.colored_tverberg_two_mul_plus_minus

/-- info: 'TopComb.colored_tverberg_two_mul_plus_minus' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colored_tverberg_two_mul_plus_minus

-- Introduction: Soberón's theorem on equal barycentric coordinates.
#check TopComb.equal_barycentric_plus_minus

/-- info: 'TopComb.equal_barycentric_plus_minus' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equal_barycentric_plus_minus

-- Remark after Theorem 1.1: the signs for points in strong general position.
#check TopComb.IsPlusMinusPartition.exists_mem_and_sign_of_strongGenPos

/-- info: 'TopComb.IsPlusMinusPartition.exists_mem_and_sign_of_strongGenPos' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPlusMinusPartition.exists_mem_and_sign_of_strongGenPos

-- Remark after Theorem 1.1: uniqueness of the point.
#check TopComb.IsPlusMinusPartition.eq_of_strongGenPos

/-- info: 'TopComb.IsPlusMinusPartition.eq_of_strongGenPos' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPlusMinusPartition.eq_of_strongGenPos
