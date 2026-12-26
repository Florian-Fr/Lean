import TopComb.Index.InvolutionFixedPoint

/-! Axiom checks for `TopComb.Index.InvolutionFixedPoint`. -/

#check TopComb.Involution.exists_map_eq_of_contractible

/--
info: 'TopComb.Involution.exists_map_eq_of_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Involution.exists_map_eq_of_contractible

#check TopComb.Involution.exists_fixedPoint_of_injective

/--
info: 'TopComb.Involution.exists_fixedPoint_of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Involution.exists_fixedPoint_of_injective

#check TopComb.Involution.exists_fixedPoint

/--
info: 'TopComb.Involution.exists_fixedPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Involution.exists_fixedPoint
