import TopComb.HobbyRice.PhaseEnergy

/-! # Axiom audit of the library: smooth annihilating phases have no bounded energy for p > 1

Checks that the results listed here depend on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. Run with `lake env lean -DwarningAsError=true Audit/PhaseEnergy.lean`. -/

-- Theorem 8 of arXiv:1212.5759
#check TopComb.HobbyRice.exists_norm_eq_lt_annihilatorEnergy

/--
info: 'TopComb.HobbyRice.exists_norm_eq_lt_annihilatorEnergy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HobbyRice.exists_norm_eq_lt_annihilatorEnergy

-- The case of the L¹ norm
#check TopComb.HobbyRice.exists_l1Norm_eq_lt_annihilatorEnergy

/--
info: 'TopComb.HobbyRice.exists_l1Norm_eq_lt_annihilatorEnergy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HobbyRice.exists_l1Norm_eq_lt_annihilatorEnergy

-- The scaling inequality
#check TopComb.HobbyRice.le_annihilatorEnergy_shrink

/--
info: 'TopComb.HobbyRice.le_annihilatorEnergy_shrink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HobbyRice.le_annihilatorEnergy_shrink

#check TopComb.HobbyRice.norm_derivWithin_exp_phase

/--
info: 'TopComb.HobbyRice.norm_derivWithin_exp_phase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HobbyRice.norm_derivWithin_exp_phase
