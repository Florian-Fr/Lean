module

import TopComb.AdditiveInvariant.GSpaces

/-!
# Axiom audit for functorial additive invariants

`AdditiveInvariant/`: Lück's functorial additive invariants (T. tom Dieck, *Transformation
Groups*, IV (1.28)–(1.33)): the universal functorial additive invariant by the Grothendieck
construction, the universal additive invariant `B(P)`, the restriction formula and the natural
pairings of the product formulas, for small categories with an additive structure, and the
admissible categories of `G`-spaces. Every guarded axiom list is contained in
`[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.FunctorialAdditiveInvariant.isUniversal_toAdditiveInvariant
/--
info: 'TopComb.FunctorialAdditiveInvariant.isUniversal_toAdditiveInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FunctorialAdditiveInvariant.isUniversal_toAdditiveInvariant

#check @TopComb.AdditiveStructure.isUniversal_universal
/--
info: 'TopComb.AdditiveStructure.isUniversal_universal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveStructure.isUniversal_universal

#check @TopComb.exists_isUniversal
/--
info: 'TopComb.exists_isUniversal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isUniversal

#check @TopComb.FunctorialAdditiveInvariant.exists_unique_restriction
/--
info: 'TopComb.FunctorialAdditiveInvariant.exists_unique_restriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FunctorialAdditiveInvariant.exists_unique_restriction

#check @TopComb.FunctorialAdditiveInvariant.exists_unique_pairing
/--
info: 'TopComb.FunctorialAdditiveInvariant.exists_unique_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FunctorialAdditiveInvariant.exists_unique_pairing

#check @TopComb.GSpaceCat.GHomotopic.comp_left
/--
info: 'TopComb.GSpaceCat.GHomotopic.comp_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.GHomotopic.comp_left

#check @TopComb.GSpaceCat.GHomotopic.comp_right
/--
info: 'TopComb.GSpaceCat.GHomotopic.comp_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.GHomotopic.comp_right

#check @TopComb.GSpaceCat.isGHomotopyEquiv_id
/--
info: 'TopComb.GSpaceCat.isGHomotopyEquiv_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.isGHomotopyEquiv_id

#check @TopComb.GSpaceCat.Admissible
/--
info: 'TopComb.GSpaceCat.Admissible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.Admissible

#check @TopComb.FunctorialAdditiveInvariant
/--
info: 'TopComb.FunctorialAdditiveInvariant' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FunctorialAdditiveInvariant
