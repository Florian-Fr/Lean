module

import TopComb.Simplicial.BierBistellar

/-! # Axiom audit of the library: Bier spheres are spheres

Prints the principal statements of `TopComb/Simplicial/BierBistellar.lean` (Theorem 5.6.2 of
J. Matoušek, *Using the Borsuk–Ulam Theorem*: bistellar flips, Bier complexes as combinatorial
spheres, and the homeomorphism of their realizations with spheres) and checks that each depends on
no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/BierBistellar.lean`. -/

#check TopComb.Bistellar.isCombinatorialSphere_of_flip
/--
info: 'TopComb.Bistellar.isCombinatorialSphere_of_flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bistellar.isCombinatorialSphere_of_flip

#check TopComb.Bier.bierPre_singleton_empty
/--
info: 'TopComb.Bier.bierPre_singleton_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.bierPre_singleton_empty

#check TopComb.Bier.isCombinatorialSphere_bierPre_insert
/--
info: 'TopComb.Bier.isCombinatorialSphere_bierPre_insert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.isCombinatorialSphere_bierPre_insert

#check TopComb.Bier.isCombinatorialSphere_bierPre
/--
info: 'TopComb.Bier.isCombinatorialSphere_bierPre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.isCombinatorialSphere_bierPre

#check TopComb.Bier.realization_bierComplex_eq
/--
info: 'TopComb.Bier.realization_bierComplex_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.realization_bierComplex_eq

#check TopComb.Bier.nonempty_homeomorph_realization_bierComplex
/--
info: 'TopComb.Bier.nonempty_homeomorph_realization_bierComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.nonempty_homeomorph_realization_bierComplex

#check TopComb.Bier.realization_bierComplex_eq_empty
/--
info: 'TopComb.Bier.realization_bierComplex_eq_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.realization_bierComplex_eq_empty

#check TopComb.Bier.ncard_vertices_bierComplex_le
/--
info: 'TopComb.Bier.ncard_vertices_bierComplex_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bier.ncard_vertices_bierComplex_le
