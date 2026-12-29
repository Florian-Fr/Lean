import TopComb.Evasive.MonotoneMapCollapse
import TopComb.PosetHomology.ClosureMoebius

/-! # Axiom audit of the library: collapsing along monotone poset maps

Source: D. N. Kozlov, *Collapsing along monotone poset maps*, arXiv:math/0503416. Each result is
checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular
on no `sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/MonotoneMapCollapse.lean`. The
file imports only the modules of the results it checks, not the root `TopComb`. -/

-- Theorem 3.1.
#check TopComb.Nerve.neReducesTo_orderComplex_of_monotoneMap

/-- info: 'TopComb.Nerve.neReducesTo_orderComplex_of_monotoneMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.neReducesTo_orderComplex_of_monotoneMap

-- Theorem 3.1, the last clause.
#check TopComb.Nerve.collapsesTo_orderComplex_of_monotoneMap

/-- info: 'TopComb.Nerve.collapsesTo_orderComplex_of_monotoneMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsesTo_orderComplex_of_monotoneMap

-- Theorem 3.1 for subsets of a poset.
#check TopComb.Nerve.neReducesTo_fullSub_of_monotoneMap

/-- info: 'TopComb.Nerve.neReducesTo_fullSub_of_monotoneMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.neReducesTo_fullSub_of_monotoneMap

-- Corollary 3.2.
#check TopComb.Nerve.neReducesTo_orderComplex_range

/-- info: 'TopComb.Nerve.neReducesTo_orderComplex_range' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.neReducesTo_orderComplex_range

-- The abstract: increasing maps of finite posets.
#check TopComb.Nerve.collapsesTo_orderComplex_range_of_le

/-- info: 'TopComb.Nerve.collapsesTo_orderComplex_range_of_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsesTo_orderComplex_range_of_le

-- Proposition 3.3.
#check TopComb.Nerve.isNonevasive_join_of_monotoneMap

/-- info: 'TopComb.Nerve.isNonevasive_join_of_monotoneMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_join_of_monotoneMap

-- Proposition 3.3, points that are moved down.
#check TopComb.Nerve.isNonevasive_Iio_of_lt

/-- info: 'TopComb.Nerve.isNonevasive_Iio_of_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_Iio_of_lt

-- Proposition 3.3, points that are moved up.
#check TopComb.Nerve.isNonevasive_Ioi_of_lt

/-- info: 'TopComb.Nerve.isNonevasive_Ioi_of_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_Ioi_of_lt

-- Proposition 2.2.
#check TopComb.Nerve.existsUnique_increasing_comp_decreasing

/-- info: 'TopComb.Nerve.existsUnique_increasing_comp_decreasing' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.existsUnique_increasing_comp_decreasing

-- Proposition 2.2, the role of the second equation.
#check TopComb.Nerve.not_existsUnique_increasing_comp_decreasing_of_comp_eq

/-- info: 'TopComb.Nerve.not_existsUnique_increasing_comp_decreasing_of_comp_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.not_existsUnique_increasing_comp_decreasing_of_comp_eq

-- Corollary 3.4 if the least element is fixed.
#check TopComb.sum_mu_iterate_eq_top

/-- info: 'TopComb.sum_mu_iterate_eq_top' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_mu_iterate_eq_top

-- Corollary 3.4 if the least element is not fixed.
#check TopComb.sum_mu_iterate_eq_zero

/-- info: 'TopComb.sum_mu_iterate_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_mu_iterate_eq_zero

-- The stabilization of an increasing map.
#check TopComb.isFixedPt_iterate_card

/-- info: 'TopComb.isFixedPt_iterate_card' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFixedPt_iterate_card

-- Crapo's closure theorem.
#check TopComb.sum_mu_closure_eq

/-- info: 'TopComb.sum_mu_closure_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_mu_closure_eq

-- Crapo's closure theorem if the least element is not closed.
#check TopComb.sum_mu_closure_eq_zero

/-- info: 'TopComb.sum_mu_closure_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_mu_closure_eq_zero

-- Sets that contain the closed elements.
#check TopComb.sum_mu_closure_eq_sum_subtype

/-- info: 'TopComb.sum_mu_closure_eq_sum_subtype' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_mu_closure_eq_sum_subtype
