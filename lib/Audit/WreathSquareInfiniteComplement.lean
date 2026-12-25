module

import TopComb.WreathSquare.InfiniteComplement

/-! # Axiom audit of the library: the complement of the polynomial part

Prints the statements on the span `infiniteComplement m` of the elements of the additive basis of
the cohomology of the iterated wreath product `𝒮_m` that are not monomials in the classes `V_{m,r}`,
and on the kernel of the restriction to the regular elementary abelian subgroup. Checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/WreathSquareInfiniteComplement.lean`. -/

#check @TopComb.WreathTower.mem_complement_iff
/--
info: 'TopComb.WreathTower.mem_complement_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.mem_complement_iff

#check @TopComb.WreathTower.infiniteComplement
/--
info: 'TopComb.WreathTower.infiniteComplement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.infiniteComplement

#check @TopComb.WreathTower.infiniteComplement_eq_ker
/--
info: 'TopComb.WreathTower.infiniteComplement_eq_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.infiniteComplement_eq_ker

#check @TopComb.WreathTower.isCompl_infiniteComplement
/--
info: 'TopComb.WreathTower.isCompl_infiniteComplement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.isCompl_infiniteComplement

#check @TopComb.WreathTower.cls_mem_infiniteComplement_iff
/--
info: 'TopComb.WreathTower.cls_mem_infiniteComplement_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.cls_mem_infiniteComplement_iff
