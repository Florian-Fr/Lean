import TopComb.Combinatorics.ZeroSumCopies

/-!
# Zero-sum copies of hypergraphs: statement and axiom audit

Results of Y. Caro, *On zero-sum delta-systems and multiple copies of hypergraphs* (1991).
-/

#check TopComb.HasZeroSumCopies
#check TopComb.copies

#check TopComb.sum_copies
#check TopComb.HasZeroSumCopies.copies
#check TopComb.exists_coloring_no_zero_sum_deltaSystem

/-- info: 'TopComb.sum_copies' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_copies

/-- info: 'TopComb.HasZeroSumCopies.copies' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasZeroSumCopies.copies

/-- info: 'TopComb.exists_coloring_no_zero_sum_deltaSystem' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coloring_no_zero_sum_deltaSystem
