import TopComb.Tverberg.NumberLower
import TopComb.Tverberg.VanKampenFlores
import TopComb.NumberTheory.BertrandSharp

/-! Check the public statements and reject any axiom beyond Lean's three standard axioms. -/

#check TopComb.tverbergAt_iff_not_exists_isAlmostEmb
#check TopComb.TverbergAt.mono
#check TopComb.tverbergAt_of_isPrimePow
#check TopComb.TverbergAt.of_delete_vertices
#check TopComb.exists_tverbergAt
#check TopComb.tverbergAt_tverbergNumber
#check TopComb.tverbergNumber_le_iff
#check TopComb.tverbergNumber_le_of_le_isPrimePow
#check TopComb.tverbergAt_of_joinPower
#check TopComb.mul_tverbergNumber_le
#check TopComb.isAlmostEmb_colorMass
#check TopComb.exists_isAlmostEmb_of_small_simplex
#check TopComb.tverbergNumber_ge_affine
#check TopComb.tverbergNumber_eq_of_isPrimePow
#check TopComb.topPrescribableAt_skel_of_tverbergAt
#check TopComb.van_kampen_flores_general
#check TopComb.exists_prime_lt_and_le_two_mul_sub_three
#check TopComb.exists_prime_ge_and_le_two_mul_sub_five

/-- info: 'TopComb.tverbergAt_iff_not_exists_isAlmostEmb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.tverbergAt_iff_not_exists_isAlmostEmb

/-- info: 'TopComb.TverbergAt.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.TverbergAt.mono

/-- info: 'TopComb.tverbergAt_of_isPrimePow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.tverbergAt_of_isPrimePow

/-- info: 'TopComb.TverbergAt.of_delete_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.TverbergAt.of_delete_vertices

/-- info: 'TopComb.exists_tverbergAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_tverbergAt

/-- info: 'TopComb.tverbergAt_tverbergNumber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.tverbergAt_tverbergNumber

/-- info: 'TopComb.tverbergNumber_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.tverbergNumber_le_iff

/-- info: 'TopComb.tverbergNumber_le_of_le_isPrimePow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.tverbergNumber_le_of_le_isPrimePow

/-- info: 'TopComb.tverbergAt_of_joinPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.tverbergAt_of_joinPower

/-- info: 'TopComb.mul_tverbergNumber_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.mul_tverbergNumber_le

/-- info: 'TopComb.isAlmostEmb_colorMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isAlmostEmb_colorMass

/-- info: 'TopComb.exists_isAlmostEmb_of_small_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_isAlmostEmb_of_small_simplex

/-- info: 'TopComb.tverbergNumber_ge_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.tverbergNumber_ge_affine

/-- info: 'TopComb.tverbergNumber_eq_of_isPrimePow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.tverbergNumber_eq_of_isPrimePow

/-- info: 'TopComb.topPrescribableAt_skel_of_tverbergAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.topPrescribableAt_skel_of_tverbergAt

/-- info: 'TopComb.van_kampen_flores_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.van_kampen_flores_general

/-- info: 'TopComb.exists_prime_lt_and_le_two_mul_sub_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_prime_lt_and_le_two_mul_sub_three

/-- info: 'TopComb.exists_prime_ge_and_le_two_mul_sub_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_prime_ge_and_le_two_mul_sub_five
