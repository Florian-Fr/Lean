import TopComb.ShellabilityObstructions.Bands
import TopComb.ShellabilityObstructions.IntervalOrders

/-! # Axiom audit of the library: obstructions to shellability

Source: M. L. Wachs, *Obstructions to shellability*, arXiv:math/9707216. Each result is checked to
depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/ShellabilityObstructions.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`. -/

open TopComb

-- Obstructions are the minimal complexes that are not shellable.
#check ShellabilityObstructions.exists_isObstruction

/-- info:
  'TopComb.ShellabilityObstructions.exists_isObstruction'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShellabilityObstructions.exists_isObstruction

-- Proposition 1.
#check ShellabilityObstructions.exists_isObstruction_dimension_eq

/-- info:
  'TopComb.ShellabilityObstructions.exists_isObstruction_dimension_eq'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShellabilityObstructions.exists_isObstruction_dimension_eq

-- Proposition 2.
#check ShellabilityObstructions.isObstruction_iff_of_dimension_one

/-- info:
  'TopComb.ShellabilityObstructions.isObstruction_iff_of_dimension_one'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShellabilityObstructions.isObstruction_iff_of_dimension_one

-- Theorem 3.
#check ShellabilityObstructions.IsObstruction.ncard_vertices_le

/-- info:
  'TopComb.ShellabilityObstructions.IsObstruction.ncard_vertices_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShellabilityObstructions.IsObstruction.ncard_vertices_le

-- Corollary 4.
#check ShellabilityObstructions.exists_not_isNonpureShellable_restrict

/-- info:
  'TopComb.ShellabilityObstructions.exists_not_isNonpureShellable_restrict'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShellabilityObstructions.exists_not_isNonpureShellable_restrict

-- Theorem 5.
#check ShellabilityObstructions.exists_isObstruction_dimension_two

/-- info:
  'TopComb.ShellabilityObstructions.exists_isObstruction_dimension_two'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShellabilityObstructions.exists_isObstruction_dimension_two

-- Lemma 6.
#check ShellabilityObstructions.isNonpureShellable_of_link

/-- info:
  'TopComb.ShellabilityObstructions.isNonpureShellable_of_link'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShellabilityObstructions.isNonpureShellable_of_link

-- Theorem 7.
#check ShellabilityObstructions.not_isObstruction_of_two_facets

/-- info:
  'TopComb.ShellabilityObstructions.not_isObstruction_of_two_facets'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShellabilityObstructions.not_isObstruction_of_two_facets

-- Theorem 7, pseudomanifolds.
#check ShellabilityObstructions.not_isObstruction_of_isClosedWeakPseudomanifold

/-- info:
  'TopComb.ShellabilityObstructions.not_isObstruction_of_isClosedWeakPseudomanifold'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShellabilityObstructions.not_isObstruction_of_isClosedWeakPseudomanifold

-- Theorem 7, manifolds.
#check ShellabilityObstructions.not_isObstruction_of_chartedSpace

/-- info:
  'TopComb.ShellabilityObstructions.not_isObstruction_of_chartedSpace'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShellabilityObstructions.not_isObstruction_of_chartedSpace

-- Proposition 8.
#check ShellabilityObstructions.isNonpureShellable_of_isPure_restrict

/-- info:
  'TopComb.ShellabilityObstructions.isNonpureShellable_of_isPure_restrict'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShellabilityObstructions.isNonpureShellable_of_isPure_restrict

-- Proposition 9, the number of the vertices.
#check ShellabilityObstructions.IsPurityObstruction.ncard_vertices

/-- info:
  'TopComb.ShellabilityObstructions.IsPurityObstruction.ncard_vertices'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShellabilityObstructions.IsPurityObstruction.ncard_vertices

-- Proposition 9, examples.
#check ShellabilityObstructions.isPurityObstruction_skeletonWithFace

/-- info:
  'TopComb.ShellabilityObstructions.isPurityObstruction_skeletonWithFace'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShellabilityObstructions.isPurityObstruction_skeletonWithFace

-- Interval orders and intervals of a linear order.
#check isIntervalOrder_iff_exists_intervals

/-- info:
  'TopComb.isIntervalOrder_iff_exists_intervals'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIntervalOrder_iff_exists_intervals

-- Proposition 10.
#check IsIntervalOrder.isNonpureShellable_orderComplex

/-- info:
  'TopComb.IsIntervalOrder.isNonpureShellable_orderComplex'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsIntervalOrder.isNonpureShellable_orderComplex

-- Theorem 11.
#check IsIntervalOrder.isCLShellable

/-- info:
  'TopComb.IsIntervalOrder.isCLShellable'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsIntervalOrder.isCLShellable

-- Theorem 11, the recursive atom orderings.
#check IsIntervalOrder.isRecursiveAtomOrder

/-- info:
  'TopComb.IsIntervalOrder.isRecursiveAtomOrder'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsIntervalOrder.isRecursiveAtomOrder

-- Corollary 12.
#check IsIntervalOrder.properBetti_eq_sum

/-- info:
  'TopComb.IsIntervalOrder.properBetti_eq_sum'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsIntervalOrder.properBetti_eq_sum
