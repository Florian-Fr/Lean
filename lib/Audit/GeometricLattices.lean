module

import TopComb.CohenMacaulay.SubspaceLattice

/-!
# Axiom audit: geometric lattices

The statements of the results on semimodular lattices, geometric lattices and lattices of subspaces,
and a check that they depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

#check TopComb.length_eq_of_isUpperModularLattice
/--
info: 'TopComb.length_eq_of_isUpperModularLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.length_eq_of_isUpperModularLattice

#check TopComb.height_covBy
/--
info: 'TopComb.height_covBy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.height_covBy

#check TopComb.sum_mu_sup_eq
/--
info: 'TopComb.sum_mu_sup_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_mu_sup_eq

#check TopComb.mu_bot_eq_neg_sum_covBy
/--
info: 'TopComb.mu_bot_eq_neg_sum_covBy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mu_bot_eq_neg_sum_covBy

#check TopComb.mu_bot_pos
/--
info: 'TopComb.mu_bot_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mu_bot_pos

#check TopComb.isELLabeling_firstAtom
/--
info: 'TopComb.isELLabeling_firstAtom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isELLabeling_firstAtom

#check TopComb.isNonpureShellable_orderComplex_geometricLattice
/--
info: 'TopComb.isNonpureShellable_orderComplex_geometricLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNonpureShellable_orderComplex_geometricLattice

#check TopComb.nonempty_homotopyEquiv_sphereWedge_geometricLattice
/--
info: 'TopComb.nonempty_homotopyEquiv_sphereWedge_geometricLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphereWedge_geometricLattice

#check TopComb.natCard_isCompl
/--
info: 'TopComb.natCard_isCompl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natCard_isCompl

#check TopComb.natCard_covBy_not_le
/--
info: 'TopComb.natCard_covBy_not_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natCard_covBy_not_le

#check TopComb.mu_bot_submodule
/--
info: 'TopComb.mu_bot_submodule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mu_bot_submodule

#check TopComb.isNonpureShellable_orderComplex_submodule
/--
info: 'TopComb.isNonpureShellable_orderComplex_submodule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNonpureShellable_orderComplex_submodule

#check TopComb.nonempty_homotopyEquiv_sphereWedge_submodule
/--
info: 'TopComb.nonempty_homotopyEquiv_sphereWedge_submodule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphereWedge_submodule

#check TopComb.nonempty_homotopyEquiv_sphereBouquet_submodule
/--
info: 'TopComb.nonempty_homotopyEquiv_sphereBouquet_submodule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphereBouquet_submodule
