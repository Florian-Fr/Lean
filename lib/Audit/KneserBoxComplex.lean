module

import TopComb.Index.KneserBoxComplex

/-! # Axiom audit of the library: the box complex of a Kneser graph

Prints the principal statements of `TopComb/Index/KneserBoxComplex.lean` and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/KneserBoxComplex.lean`. -/

#check TopComb.isGreatest_card_union_colorabilityDefect
/-- info: 'TopComb.isGreatest_card_union_colorabilityDefect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGreatest_card_union_colorabilityDefect

#check TopComb.card_filter_sum_mul_pow_eq_zero_le
/-- info: 'TopComb.card_filter_sum_mul_pow_eq_zero_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_filter_sum_mul_pow_eq_zero_le

#check TopComb.BoxComplex.coindexGE_kneserGraph
/-- info: 'TopComb.BoxComplex.coindexGE_kneserGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.coindexGE_kneserGraph
