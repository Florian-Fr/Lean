import TopComb.Convex.OrthonormalPlanks
import TopComb.Convex.SymmetricPlankTheorem

/-! # Axiom audit of the library: Ball's plank theorem for symmetric convex bodies

Source: A. Akopyan, A. Polyanskii, *A short proof of Ball's plank theorem*, arXiv:2609.36163. Each
result is checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/SymmetricPlankTheorem.lean`. The file imports only the modules of the results it checks, not
the root `TopComb`. -/

-- Ball's plank theorem in `ℝᵈ`.
#check TopComb.SymmetricPlanks.one_le_sum_relativeWidth_euclidean

/-- info: 'TopComb.SymmetricPlanks.one_le_sum_relativeWidth_euclidean' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricPlanks.one_le_sum_relativeWidth_euclidean

-- Ball's plank theorem for closed planks.
#check TopComb.SymmetricPlanks.one_le_sum_relativeWidth

/-- info: 'TopComb.SymmetricPlanks.one_le_sum_relativeWidth' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricPlanks.one_le_sum_relativeWidth

-- Ball's plank theorem for open planks.
#check TopComb.SymmetricPlanks.one_lt_sum_relativeWidth

/-- info: 'TopComb.SymmetricPlanks.one_lt_sum_relativeWidth' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricPlanks.one_lt_sum_relativeWidth

-- The core theorem.
#check TopComb.SymmetricPlanks.exists_norm_le_sqrt_card_forall_one_le

/-- info: 'TopComb.SymmetricPlanks.exists_norm_le_sqrt_card_forall_one_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricPlanks.exists_norm_le_sqrt_card_forall_one_le

-- The core theorem with weights.
#check TopComb.SymmetricPlanks.exists_norm_sq_le_forall_le_abs_sub

/-- info: 'TopComb.SymmetricPlanks.exists_norm_sq_le_forall_le_abs_sub' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricPlanks.exists_norm_sq_le_forall_le_abs_sub

-- The extremal orthonormal family.
#check TopComb.SymmetricPlanks.exists_orthonormal_forall_mul_eq

/-- info: 'TopComb.SymmetricPlanks.exists_orthonormal_forall_mul_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricPlanks.exists_orthonormal_forall_mul_eq

-- The choice of signs.
#check TopComb.SymmetricPlanks.exists_signs

/-- info: 'TopComb.SymmetricPlanks.exists_signs' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricPlanks.exists_signs
