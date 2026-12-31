import TopComb.StrassenProduct.Tower

/-! # Strassen multiplication in ordered reduction -/

#check TopComb.StrassenProduct.identity
/-- info: 'TopComb.StrassenProduct.identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.identity

#check TopComb.StrassenProduct.product_eq
/-- info: 'TopComb.StrassenProduct.product_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.product_eq

#check TopComb.StrassenProduct.exact_cost
/-- info: 'TopComb.StrassenProduct.exact_cost' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.exact_cost

#check TopComb.StrassenProduct.evaluate_eq
/-- info: 'TopComb.StrassenProduct.evaluate_eq' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.evaluate_eq

#check TopComb.StrassenProduct.program_pair
/-- info: 'TopComb.StrassenProduct.program_pair' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.program_pair

#check TopComb.StrassenProduct.program_spec
/-- info: 'TopComb.StrassenProduct.program_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.program_spec

#check TopComb.StrassenProduct.base
/-- info: 'TopComb.StrassenProduct.base' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.base

#check TopComb.StrassenProduct.exponent_gt
/-- info: 'TopComb.StrassenProduct.exponent_gt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.exponent_gt

#check TopComb.StrassenProduct.exponent_lt
/-- info: 'TopComb.StrassenProduct.exponent_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.exponent_lt

#check TopComb.StrassenProduct.power
/-- info: 'TopComb.StrassenProduct.power' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.power

#check TopComb.StrassenProduct.price_pow
/-- info: 'TopComb.StrassenProduct.price_pow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.price_pow

#check TopComb.StrassenProduct.price_le
/-- info: 'TopComb.StrassenProduct.price_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.price_le

#check TopComb.StrassenProduct.expense_plus
/-- info: 'TopComb.StrassenProduct.expense_plus' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.expense_plus

#check TopComb.StrassenProduct.expense_tile
/-- info: 'TopComb.StrassenProduct.expense_tile' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.expense_tile

#check TopComb.StrassenProduct.expense_node
/-- info: 'TopComb.StrassenProduct.expense_node' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.expense_node

#check TopComb.StrassenProduct.calls_le
/-- info: 'TopComb.StrassenProduct.calls_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.calls_le

#check TopComb.StrassenProduct.expense_le
/-- info: 'TopComb.StrassenProduct.expense_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.expense_le

#check TopComb.StrassenProduct.tileProgram_eq
/-- info: 'TopComb.StrassenProduct.tileProgram_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.tileProgram_eq

#check TopComb.StrassenProduct.process_eq
/-- info: 'TopComb.StrassenProduct.process_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.process_eq

#check TopComb.StrassenProduct.execute_eq
/-- info: 'TopComb.StrassenProduct.execute_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.execute_eq

#check TopComb.StrassenProduct.passes_eq
/-- info: 'TopComb.StrassenProduct.passes_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.passes_eq

#check TopComb.StrassenProduct.solve_dyadic
/-- info: 'TopComb.StrassenProduct.solve_dyadic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.solve_dyadic

#check TopComb.StrassenProduct.two_dyadic
/-- info: 'TopComb.StrassenProduct.two_dyadic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.two_dyadic

#check TopComb.StrassenProduct.atGrade_eq
/-- info: 'TopComb.StrassenProduct.atGrade_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.atGrade_eq

#check TopComb.StrassenProduct.atGrade_selected
/-- info: 'TopComb.StrassenProduct.atGrade_selected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.atGrade_selected

#check TopComb.StrassenProduct.dyadic
/-- info: 'TopComb.StrassenProduct.dyadic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.dyadic

#check TopComb.StrassenProduct.atGrade_weight
/-- info: 'TopComb.StrassenProduct.atGrade_weight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.atGrade_weight

#check TopComb.StrassenProduct.coefficient_bound
/-- info: 'TopComb.StrassenProduct.coefficient_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.coefficient_bound

#check TopComb.StrassenProduct.perGrade
/-- info: 'TopComb.StrassenProduct.perGrade' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.perGrade

#check TopComb.StrassenProduct.total
/-- info: 'TopComb.StrassenProduct.total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.total

#check TopComb.StrassenProduct.exponent_bound
/-- info: 'TopComb.StrassenProduct.exponent_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.exponent_bound

#check TopComb.StrassenProduct.reduction
/-- info: 'TopComb.StrassenProduct.reduction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrassenProduct.reduction
