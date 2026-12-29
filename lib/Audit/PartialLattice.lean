import TopComb.Evasive.PartialLattice

/-! # Axiom audit of the library: posets in which one element has a join or a meet with every element

Source: J. D. Farley, *A Conjecture of Kozlov from the 1998 Proceedings of the American Mathematical
Society*, arXiv:2201.01491. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/PartialLattice.lean`. The file imports only the module of
the results it checks, not the root `TopComb`. -/

-- Theorem 3 for order complexes.
#check TopComb.Nerve.isNonevasive_fullSub_of_forall_chain

/-- info: 'TopComb.Nerve.isNonevasive_fullSub_of_forall_chain' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_fullSub_of_forall_chain

-- Theorem 8.
#check TopComb.Nerve.isNonevasive_orderComplex_of_isGLB_isLUB

/-- info: 'TopComb.Nerve.isNonevasive_orderComplex_of_isGLB_isLUB' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_orderComplex_of_isGLB_isLUB

-- Lemma 12.
#check TopComb.Nerve.HasJoinOrMeet.diff_singleton

/-- info: 'TopComb.Nerve.HasJoinOrMeet.diff_singleton' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.HasJoinOrMeet.diff_singleton

-- Lemma 13.
#check TopComb.Nerve.HasJoinOrMeet.comparable

/-- info: 'TopComb.Nerve.HasJoinOrMeet.comparable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.HasJoinOrMeet.comparable

-- Theorem 14 for subsets.
#check TopComb.Nerve.HasJoinOrMeet.isNonevasive

/-- info: 'TopComb.Nerve.HasJoinOrMeet.isNonevasive' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.HasJoinOrMeet.isNonevasive

-- Theorem 14.
#check TopComb.Nerve.isNonevasive_orderComplex_of_isLUB_or_isGLB'

/-- info: 'TopComb.Nerve.isNonevasive_orderComplex_of_isLUB_or_isGLB'' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_orderComplex_of_isLUB_or_isGLB'

-- Corollary 15, the conjecture of Kozlov.
#check TopComb.Nerve.isNonevasive_orderComplex_of_isLUB_or_isGLB

/-- info: 'TopComb.Nerve.isNonevasive_orderComplex_of_isLUB_or_isGLB' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_orderComplex_of_isLUB_or_isGLB

-- Collapsibility.
#check TopComb.Nerve.collapsible_orderComplex_of_isLUB_or_isGLB

/-- info: 'TopComb.Nerve.collapsible_orderComplex_of_isLUB_or_isGLB' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsible_orderComplex_of_isLUB_or_isGLB

-- Contractibility.
#check TopComb.Nerve.contractibleSpace_orderComplex_of_isLUB_or_isGLB

/-- info: 'TopComb.Nerve.contractibleSpace_orderComplex_of_isLUB_or_isGLB' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.contractibleSpace_orderComplex_of_isLUB_or_isGLB

-- The case of lattices.
#check TopComb.Nerve.isLUB_or_isGLB_not_isCompl

/-- info: 'TopComb.Nerve.isLUB_or_isGLB_not_isCompl' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isLUB_or_isGLB_not_isCompl

-- Theorem 2 and Example 6 in the form used: decreasing maps.
#check TopComb.Nerve.isNonevasive_fullSub_of_decreasing

/-- info: 'TopComb.Nerve.isNonevasive_fullSub_of_decreasing' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_fullSub_of_decreasing

-- Lemma 5 in the form used: removing an element.
#check TopComb.Nerve.neReducesTo_fullSub_diff_singleton

/-- info: 'TopComb.Nerve.neReducesTo_fullSub_diff_singleton' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.neReducesTo_fullSub_diff_singleton

-- Corollary 10: elements comparable to all others.
#check TopComb.Nerve.isNonevasive_fullSub_of_comparable

/-- info: 'TopComb.Nerve.isNonevasive_fullSub_of_comparable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_fullSub_of_comparable
