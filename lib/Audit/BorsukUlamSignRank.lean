import TopComb.BorsukUlamSignRank

/-! # Axiom audit of the library: sign rank with margin from the Borsuk-Ulam theorem

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/BorsukUlamSignRank.lean`. -/

#check TopComb.BorsukUlam.exists_finset_le_finrank_of_margin
/-- info: 'TopComb.BorsukUlam.exists_finset_le_finrank_of_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlam.exists_finset_le_finrank_of_margin

#check TopComb.BorsukUlam.exists_finset_isMarginRealization_iff
/-- info: 'TopComb.BorsukUlam.exists_finset_isMarginRealization_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlam.exists_finset_isMarginRealization_iff

#check TopComb.BorsukUlam.le_finrank_of_isMarginRealization
/-- info: 'TopComb.BorsukUlam.le_finrank_of_isMarginRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlam.le_finrank_of_isMarginRealization
