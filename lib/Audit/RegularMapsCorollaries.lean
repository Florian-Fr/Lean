module

import TopComb.RegularMaps.Corollaries

/-! # Axiom audit of the library: further bounds for regular and skew maps

Prints the statements on the comparison of the lower bounds for regular and skew maps, and the
bounds that follow from it. Checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/RegularMapsCorollaries.lean`. -/

#check TopComb.RegularMaps.log_two_pow_add
/-- info: 'TopComb.RegularMaps.log_two_pow_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.log_two_pow_add

#check TopComb.RegularMaps.regularBound_eq
/-- info: 'TopComb.RegularMaps.regularBound_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.regularBound_eq

#check TopComb.RegularMaps.skewBound_eq
/-- info: 'TopComb.RegularMaps.skewBound_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.skewBound_eq

#check TopComb.RegularMaps.exists_eq_two_pow_add
/-- info: 'TopComb.RegularMaps.exists_eq_two_pow_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.exists_eq_two_pow_add

#check TopComb.RegularMaps.exists_digits_eq
/-- info: 'TopComb.RegularMaps.exists_digits_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.exists_digits_eq

#check TopComb.RegularMaps.regularBound_two_pow
/-- info: 'TopComb.RegularMaps.regularBound_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.regularBound_two_pow

#check TopComb.RegularMaps.half_le_regularBound
/-- info: 'TopComb.RegularMaps.half_le_regularBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.half_le_regularBound

#check TopComb.RegularMaps.even_le_regularBound
/-- info: 'TopComb.RegularMaps.even_le_regularBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.even_le_regularBound

#check TopComb.RegularMaps.skewBound_two_pow
/-- info: 'TopComb.RegularMaps.skewBound_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.skewBound_two_pow

#check TopComb.RegularMaps.skewBound_two_pow'
/-- info: 'TopComb.RegularMaps.skewBound_two_pow'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.skewBound_two_pow'

#check TopComb.RegularMaps.skewBound_two
/-- info: 'TopComb.RegularMaps.skewBound_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.skewBound_two

#check TopComb.RegularMaps.half_le_skewBound
/-- info: 'TopComb.RegularMaps.half_le_skewBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.half_le_skewBound

#check TopComb.RegularMaps.half_add_le_skewBound
/-- info: 'TopComb.RegularMaps.half_add_le_skewBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.half_add_le_skewBound

#check TopComb.RegularMaps.IsRegular.regularBound_le
/-- info: 'TopComb.RegularMaps.IsRegular.regularBound_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.IsRegular.regularBound_le

#check TopComb.RegularMaps.IsSkew.skewBound_le
/-- info: 'TopComb.RegularMaps.IsSkew.skewBound_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.IsSkew.skewBound_le

#check TopComb.RegularMaps.IsRegularSkew.regularBound_add_skewBound_le
/-- info: 'TopComb.RegularMaps.IsRegularSkew.regularBound_add_skewBound_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.IsRegularSkew.regularBound_add_skewBound_le

#check TopComb.RegularMaps.not_isRegular_of_lt
/-- info: 'TopComb.RegularMaps.not_isRegular_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isRegular_of_lt

#check TopComb.RegularMaps.not_isSkew_of_lt
/-- info: 'TopComb.RegularMaps.not_isSkew_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isSkew_of_lt

#check TopComb.RegularMaps.not_isRegularSkew_of_lt
/-- info: 'TopComb.RegularMaps.not_isRegularSkew_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isRegularSkew_of_lt

#check TopComb.RegularMaps.not_isRegular_two_pow
/-- info: 'TopComb.RegularMaps.not_isRegular_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isRegular_two_pow

#check TopComb.RegularMaps.not_isRegular_half
/-- info: 'TopComb.RegularMaps.not_isRegular_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isRegular_half

#check TopComb.RegularMaps.not_isRegular_even
/-- info: 'TopComb.RegularMaps.not_isRegular_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isRegular_even

#check TopComb.RegularMaps.not_isSkew_plane
/-- info: 'TopComb.RegularMaps.not_isSkew_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isSkew_plane

#check TopComb.RegularMaps.not_isSkew_two
/-- info: 'TopComb.RegularMaps.not_isSkew_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isSkew_two

#check TopComb.RegularMaps.not_isSkew_two_pow
/-- info: 'TopComb.RegularMaps.not_isSkew_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isSkew_two_pow

#check TopComb.RegularMaps.not_isSkew_half
/-- info: 'TopComb.RegularMaps.not_isSkew_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isSkew_half

#check TopComb.RegularMaps.not_isSkew_half_add
/-- info: 'TopComb.RegularMaps.not_isSkew_half_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isSkew_half_add

#check TopComb.RegularMaps.not_isRegularSkew_plane
/-- info: 'TopComb.RegularMaps.not_isRegularSkew_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isRegularSkew_plane

#check TopComb.RegularMaps.not_isRegularSkew_two_pow
/-- info: 'TopComb.RegularMaps.not_isRegularSkew_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isRegularSkew_two_pow

#check TopComb.RegularMaps.not_isRegularSkew_two_pow_two
/-- info: 'TopComb.RegularMaps.not_isRegularSkew_two_pow_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isRegularSkew_two_pow_two

#check TopComb.RegularMaps.not_isRegularSkew_half
/-- info: 'TopComb.RegularMaps.not_isRegularSkew_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isRegularSkew_half

#check TopComb.RegularMaps.not_isRegularSkew_half_two
/-- info: 'TopComb.RegularMaps.not_isRegularSkew_half_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isRegularSkew_half_two

#check TopComb.RegularMaps.not_isRegularSkew_half_left
/-- info: 'TopComb.RegularMaps.not_isRegularSkew_half_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isRegularSkew_half_left

#check TopComb.RegularMaps.not_isRegularSkew_half_digits
/-- info: 'TopComb.RegularMaps.not_isRegularSkew_half_digits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isRegularSkew_half_digits

#check TopComb.RegularMaps.not_isRegularSkew_even
/-- info: 'TopComb.RegularMaps.not_isRegularSkew_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isRegularSkew_even

#check TopComb.RegularMaps.not_isComplexRegular_of_lt
/-- info: 'TopComb.RegularMaps.not_isComplexRegular_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isComplexRegular_of_lt

#check TopComb.RegularMaps.not_isComplexRegular_two_pow
/-- info: 'TopComb.RegularMaps.not_isComplexRegular_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isComplexRegular_two_pow

#check TopComb.RegularMaps.not_isComplexRegular_half
/-- info: 'TopComb.RegularMaps.not_isComplexRegular_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isComplexRegular_half

#check TopComb.RegularMaps.not_isComplexSkew_of_lt
/-- info: 'TopComb.RegularMaps.not_isComplexSkew_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isComplexSkew_of_lt

#check TopComb.RegularMaps.not_isComplexSkew_two
/-- info: 'TopComb.RegularMaps.not_isComplexSkew_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isComplexSkew_two

#check TopComb.RegularMaps.not_isComplexSkew_two_pow
/-- info: 'TopComb.RegularMaps.not_isComplexSkew_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isComplexSkew_two_pow

#check TopComb.RegularMaps.not_isComplexSkew_half
/-- info: 'TopComb.RegularMaps.not_isComplexSkew_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isComplexSkew_half

#check TopComb.RegularMaps.not_isComplexSkewEmbedding_of_le
/-- info: 'TopComb.RegularMaps.not_isComplexSkewEmbedding_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.not_isComplexSkewEmbedding_of_le
