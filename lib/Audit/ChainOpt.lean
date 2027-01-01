import TopComb.ChainOpt.Uniform
import TopComb.ChainOpt.Seven
import TopComb.ChainOpt.Greedy
import TopComb.ChainOpt.Test

/-! # Dimension maximization for real chain complexes -/

#check TopComb.ChainOpt.Feasible.split
/-- info: 'TopComb.ChainOpt.Feasible.split' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.Feasible.split

#check TopComb.ChainOpt.dimension_identity
/-- info: 'TopComb.ChainOpt.dimension_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.dimension_identity

#check TopComb.ChainOpt.reverse_order
/-- info: 'TopComb.ChainOpt.reverse_order' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.reverse_order

#check TopComb.ChainOpt.maximum_iff
/-- info: 'TopComb.ChainOpt.maximum_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.maximum_iff

#check TopComb.ChainOpt.euler_formula
/-- info: 'TopComb.ChainOpt.euler_formula' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.euler_formula

#check TopComb.ChainOpt.monotonicity
/-- info: 'TopComb.ChainOpt.monotonicity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.monotonicity

#check TopComb.ChainOpt.Maximum.adjacent
/-- info: 'TopComb.ChainOpt.Maximum.adjacent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.Maximum.adjacent

#check TopComb.ChainOpt.Maximum.no_drop
/-- info: 'TopComb.ChainOpt.Maximum.no_drop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.Maximum.no_drop

#check TopComb.ChainOpt.length_one
/-- info: 'TopComb.ChainOpt.length_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.length_one

#check TopComb.ChainOpt.one_total
/-- info: 'TopComb.ChainOpt.one_total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.one_total

#check TopComb.ChainOpt.length_three
/-- info: 'TopComb.ChainOpt.length_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.length_three

#check TopComb.ChainOpt.pair_feasible
/-- info: 'TopComb.ChainOpt.pair_feasible' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.pair_feasible

#check TopComb.ChainOpt.exchange_left
/-- info: 'TopComb.ChainOpt.exchange_left' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.exchange_left

#check TopComb.ChainOpt.exchange_right
/-- info: 'TopComb.ChainOpt.exchange_right' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.exchange_right

#check TopComb.ChainOpt.maximum_exists
/-- info: 'TopComb.ChainOpt.maximum_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.maximum_exists

#check TopComb.ChainOpt.two_total
/-- info: 'TopComb.ChainOpt.two_total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.two_total

#check TopComb.ChainOpt.triangle_euler
/-- info: 'TopComb.ChainOpt.triangle_euler' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.triangle_euler

#check TopComb.ChainOpt.length_two
/-- info: 'TopComb.ChainOpt.length_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.length_two

#check TopComb.ChainOpt.length_two_iff
/-- info: 'TopComb.ChainOpt.length_two_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.length_two_iff

#check TopComb.ChainOpt.attain_odd
/-- info: 'TopComb.ChainOpt.attain_odd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.attain_odd

#check TopComb.ChainOpt.odd_options
/-- info: 'TopComb.ChainOpt.odd_options' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.odd_options

#check TopComb.ChainOpt.parity_mass
/-- info: 'TopComb.ChainOpt.parity_mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.parity_mass

#check TopComb.ChainOpt.secant
/-- info: 'TopComb.ChainOpt.secant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.secant

#check TopComb.ChainOpt.secant_eq
/-- info: 'TopComb.ChainOpt.secant_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.secant_eq

#check TopComb.ChainOpt.charge_eq
/-- info: 'TopComb.ChainOpt.charge_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.charge_eq

#check TopComb.ChainOpt.spread_sum
/-- info: 'TopComb.ChainOpt.spread_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.spread_sum

#check TopComb.ChainOpt.realize_feasible
/-- info: 'TopComb.ChainOpt.realize_feasible' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.realize_feasible

#check TopComb.ChainOpt.realize_betti
/-- info: 'TopComb.ChainOpt.realize_betti' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.realize_betti

#check TopComb.ChainOpt.realize_cost
/-- info: 'TopComb.ChainOpt.realize_cost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.realize_cost

#check TopComb.ChainOpt.lower
/-- info: 'TopComb.ChainOpt.lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.lower

#check TopComb.ChainOpt.attain
/-- info: 'TopComb.ChainOpt.attain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.attain

#check TopComb.ChainOpt.balanced_maximum
/-- info: 'TopComb.ChainOpt.balanced_maximum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.balanced_maximum

#check TopComb.ChainOpt.tight
/-- info: 'TopComb.ChainOpt.tight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.tight

#check TopComb.ChainOpt.even_zero
/-- info: 'TopComb.ChainOpt.even_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.even_zero

#check TopComb.ChainOpt.mass
/-- info: 'TopComb.ChainOpt.mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.mass

#check TopComb.ChainOpt.odd_exact
/-- info: 'TopComb.ChainOpt.odd_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.odd_exact

#check TopComb.ChainOpt.even_total
/-- info: 'TopComb.ChainOpt.even_total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.even_total

#check TopComb.ChainOpt.balanced
/-- info: 'TopComb.ChainOpt.balanced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.balanced

#check TopComb.ChainOpt.ceil_eq
/-- info: 'TopComb.ChainOpt.ceil_eq' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.ceil_eq

#check TopComb.ChainOpt.even_options
/-- info: 'TopComb.ChainOpt.even_options' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.even_options

#check TopComb.ChainOpt.all_options
/-- info: 'TopComb.ChainOpt.all_options' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.all_options

#check TopComb.ChainOpt.seven_test
/-- info: 'TopComb.ChainOpt.seven_test' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.seven_test

#check TopComb.ChainOpt.seven_euler
/-- info: 'TopComb.ChainOpt.seven_euler' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.seven_euler

#check TopComb.ChainOpt.seven_forced
/-- info: 'TopComb.ChainOpt.seven_forced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.seven_forced

#check TopComb.ChainOpt.seven_bound
/-- info: 'TopComb.ChainOpt.seven_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.seven_bound

#check TopComb.ChainOpt.obstruction
/-- info: 'TopComb.ChainOpt.obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.obstruction

#check TopComb.ChainOpt.extend
/-- info: 'TopComb.ChainOpt.extend' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.extend

#check TopComb.ChainOpt.adjust_sum
/-- info: 'TopComb.ChainOpt.adjust_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.adjust_sum

#check TopComb.ChainOpt.adjust_feasible
/-- info: 'TopComb.ChainOpt.adjust_feasible' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.adjust_feasible

#check TopComb.ChainOpt.Maximum.stop
/-- info: 'TopComb.ChainOpt.Maximum.stop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.Maximum.stop

#check TopComb.ChainOpt.Maximum.separated
/-- info: 'TopComb.ChainOpt.Maximum.separated' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.Maximum.separated

#check TopComb.ChainOpt.Maximum.excess_reach
/-- info: 'TopComb.ChainOpt.Maximum.excess_reach' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.Maximum.excess_reach

#check TopComb.ChainOpt.Maximum.excess_nonpos
/-- info: 'TopComb.ChainOpt.Maximum.excess_nonpos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.Maximum.excess_nonpos

#check TopComb.ChainOpt.Maximum.rank_sum
/-- info: 'TopComb.ChainOpt.Maximum.rank_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.Maximum.rank_sum

#check TopComb.ChainOpt.total_formula
/-- info: 'TopComb.ChainOpt.total_formula' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.total_formula

#check TopComb.ChainOpt.Maximum.le_total
/-- info: 'TopComb.ChainOpt.Maximum.le_total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.Maximum.le_total

#check TopComb.ChainOpt.euler_bound
/-- info: 'TopComb.ChainOpt.euler_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.euler_bound

#check TopComb.ChainOpt.Maximum.euler_iff
/-- info: 'TopComb.ChainOpt.Maximum.euler_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.Maximum.euler_iff

#check TopComb.ChainOpt.fill_feasible
/-- info: 'TopComb.ChainOpt.fill_feasible' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.fill_feasible

#check TopComb.ChainOpt.fill_prefix
/-- info: 'TopComb.ChainOpt.fill_prefix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.fill_prefix

#check TopComb.ChainOpt.Maximum.total_eq_fill
/-- info: 'TopComb.ChainOpt.Maximum.total_eq_fill' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.Maximum.total_eq_fill

#check TopComb.ChainOpt.Maximum.fill_test
/-- info: 'TopComb.ChainOpt.Maximum.fill_test' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.Maximum.fill_test

#check TopComb.ChainOpt.seven_minimum
/-- info: 'TopComb.ChainOpt.seven_minimum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.seven_minimum

#check TopComb.ChainOpt.small_test
/-- info: 'TopComb.ChainOpt.small_test' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainOpt.small_test
