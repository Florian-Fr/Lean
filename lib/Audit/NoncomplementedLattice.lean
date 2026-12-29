import TopComb.Evasive.NoncomplementedLattice
import TopComb.PosetHomology.CrapoComplementation

/-! # Axiom audit of the library: noncomplemented lattices are nonevasive

Source: D. N. Kozlov, *Order complexes of noncomplemented lattices are nonevasive*,
arXiv:math/9704225. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/NoncomplementedLattice.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Theorem 2.4.
#check TopComb.Nerve.isNonevasive_orderComplex_not_isCompl

/-- info: 'TopComb.Nerve.isNonevasive_orderComplex_not_isCompl' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_orderComplex_not_isCompl

-- Theorem 2.4, the last clause.
#check TopComb.Nerve.collapsible_orderComplex_not_isCompl

/-- info: 'TopComb.Nerve.collapsible_orderComplex_not_isCompl' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsible_orderComplex_not_isCompl

-- The note after Theorem 2.4.
#check TopComb.Nerve.decidedWithin_isChain_not_isCompl

/-- info: 'TopComb.Nerve.decidedWithin_isChain_not_isCompl' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.decidedWithin_isChain_not_isCompl

-- Theorem 2.4 with a larger set in place of the set of complements.
#check TopComb.Nerve.isNonevasive_fullSub_of_sup_eq_top

/-- info: 'TopComb.Nerve.isNonevasive_fullSub_of_sup_eq_top' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_fullSub_of_sup_eq_top

-- The dual statement.
#check TopComb.Nerve.isNonevasive_fullSub_of_inf_eq_bot

/-- info: 'TopComb.Nerve.isNonevasive_fullSub_of_inf_eq_bot' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_fullSub_of_inf_eq_bot

-- The abstract: noncomplemented lattices are nonevasive.
#check TopComb.Nerve.isNonevasive_orderComplex_of_forall_not_isCompl

/-- info: 'TopComb.Nerve.isNonevasive_orderComplex_of_forall_not_isCompl' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_orderComplex_of_forall_not_isCompl

-- The abstract: noncomplemented lattices are collapsible.
#check TopComb.Nerve.collapsible_orderComplex_of_forall_not_isCompl

/-- info: 'TopComb.Nerve.collapsible_orderComplex_of_forall_not_isCompl' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsible_orderComplex_of_forall_not_isCompl

-- Section 1: noncomplemented lattices are contractible.
#check TopComb.Nerve.contractibleSpace_orderComplex_of_forall_not_isCompl

/-- info: 'TopComb.Nerve.contractibleSpace_orderComplex_of_forall_not_isCompl' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.contractibleSpace_orderComplex_of_forall_not_isCompl

-- Section 1: the Möbius function of a noncomplemented lattice.
#check TopComb.mu_bot_top_eq_zero_of_forall_not_isCompl

/-- info: 'TopComb.mu_bot_top_eq_zero_of_forall_not_isCompl' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mu_bot_top_eq_zero_of_forall_not_isCompl
