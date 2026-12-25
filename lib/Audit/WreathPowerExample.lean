module

import TopComb.WreathPower.SylowExample

/-! # Axiom audit of the library: a class of a Sylow subgroup of a symmetric group

Prints the statements on the power classes in the cohomology of the wreath product `G ≀ ℤ/p` and on
the class of the Sylow `p`-subgroup of the symmetric group of `(ℤ/p)^m`, `m ≥ 3`, that restricts to
zero on the translations and on the product of `p` smaller Sylow subgroups. Checks that each depends
on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/WreathPowerExample.lean`. -/

#check @TopComb.WreathPower.isCocycle_powerCochain
/--
info: 'TopComb.WreathPower.isCocycle_powerCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.isCocycle_powerCochain

#check @TopComb.WreathPower.exists_wreath_cocycle
/--
info: 'TopComb.WreathPower.exists_wreath_cocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.exists_wreath_cocycle

#check @TopComb.WreathPower.Represents.mem_cob_iff
/--
info: 'TopComb.WreathPower.Represents.mem_cob_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.Represents.mem_cob_iff

#check @TopComb.WreathPower.exists_ne_zero_of_character
/--
info: 'TopComb.WreathPower.exists_ne_zero_of_character' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.exists_ne_zero_of_character

#check @TopComb.WreathPower.triangularBlockHom
/--
info: 'TopComb.WreathPower.triangularBlockHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.triangularBlockHom

#check @TopComb.WreathPower.exists_character
/--
info: 'TopComb.WreathPower.exists_character' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.exists_character

#check @TopComb.WreathPower.exists_ne_zero_triangularPerms
/--
info: 'TopComb.WreathPower.exists_ne_zero_triangularPerms' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.exists_ne_zero_triangularPerms
