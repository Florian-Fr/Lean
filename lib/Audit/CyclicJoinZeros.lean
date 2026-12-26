import TopComb.Cyclic.JoinZeros

/-! Axiom checks for `TopComb.Cyclic.JoinZeros`. -/

#check TopComb.Cyclic.exists_mem_J_eq_zero

/--
info: 'TopComb.Cyclic.exists_mem_J_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cyclic.exists_mem_J_eq_zero

#check TopComb.Cyclic.eToJ_smul

/--
info: 'TopComb.Cyclic.eToJ_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cyclic.eToJ_smul
