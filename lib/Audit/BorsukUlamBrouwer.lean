import TopComb.BorsukUlamBrouwer

/-! # Axiom audit of the library: Brouwer's theorem from the Borsuk–Ulam theorem

Checks that the main results of `TopComb/BorsukUlamBrouwer.lean` depend on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound`. Run with `lake env lean -DwarningAsError=true
Audit/BorsukUlamBrouwer.lean`. -/

-- Volovikov's construction: an antipodal coincidence gives a fixed point.
#check TopComb.BorsukUlam.abs_eq_one_and_fixed_of_volovikovMap_eq

/--
info: 'TopComb.BorsukUlam.abs_eq_one_and_fixed_of_volovikovMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlam.abs_eq_one_and_fixed_of_volovikovMap_eq

-- The implication from the Borsuk–Ulam theorem to Brouwer's theorem.
#check TopComb.BorsukUlam.exists_fixedPoint_of_antipodal_coincidence

/--
info: 'TopComb.BorsukUlam.exists_fixedPoint_of_antipodal_coincidence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlam.exists_fixedPoint_of_antipodal_coincidence

-- Brouwer's theorem for the unit ball of a finite-dimensional normed space and for the cube.
#check TopComb.BorsukUlam.exists_fixedPoint_closedBall

/--
info: 'TopComb.BorsukUlam.exists_fixedPoint_closedBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlam.exists_fixedPoint_closedBall

#check TopComb.BorsukUlam.exists_fixedPoint_cube

/--
info: 'TopComb.BorsukUlam.exists_fixedPoint_cube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlam.exists_fixedPoint_cube

/-- info: 'TopComb.BorsukUlam.exists_antipodal_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BorsukUlam.exists_antipodal_eq_prod
