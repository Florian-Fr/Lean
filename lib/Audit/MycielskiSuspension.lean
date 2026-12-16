module

import TopComb.Nerve.MycielskiSuspension

/-! # Axiom audit: neighborhood complexes of generalized Mycielski graphs

Prints the results of `TopComb/Nerve/MycielskiSuspension.lean` (J. Matoušek, *Using the
Borsuk–Ulam Theorem*, Theorem 5.9.6: `N(M_r(G)) ≃ Σ N(G)`) and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/MycielskiSuspension.lean`. -/

#check TopComb.Nerve.contractibleSpace_poly_of_isStronglyCollapsible
/--
info: 'TopComb.Nerve.contractibleSpace_poly_of_isStronglyCollapsible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.contractibleSpace_poly_of_isStronglyCollapsible

#check TopComb.Nerve.map_suspension
/--
info: 'TopComb.Nerve.map_suspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.map_suspension

#check TopComb.Mycielski.isStronglyCollapsible_offApex
/--
info: 'TopComb.Mycielski.isStronglyCollapsible_offApex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Mycielski.isStronglyCollapsible_offApex

#check TopComb.Mycielski.link_none_eq
/--
info: 'TopComb.Mycielski.link_none_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Mycielski.link_none_eq

#check TopComb.Mycielski.nonempty_homotopyEquiv_suspension
/--
info: 'TopComb.Mycielski.nonempty_homotopyEquiv_suspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Mycielski.nonempty_homotopyEquiv_suspension
