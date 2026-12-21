module

import TopComb.LinAlg.EquivariantIsomorphismHomotopy

/-!
# Axiom audit for homotopies of equivariant isomorphisms

`LinAlg/EquivariantIsomorphismHomotopy.lean`: two equivariant isomorphisms of finite-dimensional
complex representations are homotopic through equivariant isomorphisms (T. tom Dieck,
*Transformation Groups*, Lemma II (6.1)). Every guarded axiom list is contained in
`[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.countable_setOf_det_one_add_smul_eq_zero

/--
info: 'TopComb.countable_setOf_det_one_add_smul_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.countable_setOf_det_one_add_smul_eq_zero

#check @TopComb.exists_equivariant_linearEquiv_homotopy

/--
info: 'TopComb.exists_equivariant_linearEquiv_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_linearEquiv_homotopy
