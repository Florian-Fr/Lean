module

import TopComb.Smith.Acyclic

/-!
# Axiom audit for acyclic orbit spaces

Theorem III.5.4 and parts of Theorem III.5.5 of Bredon's *Introduction to Compact Transformation
Groups* (`Smith/Acyclic.lean`).
Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Smith.isRegularAction_quotient
#check @TopComb.Smith.quotientQuotientEquiv
#check @TopComb.Smith.relChainComplexQuotientQuotientIso
#check @TopComb.Smith.IsReducedAcyclic
#check @TopComb.Smith.IsAcyclic
#check @TopComb.Smith.relAugmentation
#check @TopComb.Smith.homologyZeroEquivOfIsAcyclic

/--
info: 'TopComb.Smith.isRegularAction_quotient' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isRegularAction_quotient

/--
info: 'TopComb.Smith.relChainComplexQuotientQuotientIso' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relChainComplexQuotientQuotientIso

/--
info: 'TopComb.Smith.homologyZeroEquivOfIsAcyclic' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyZeroEquivOfIsAcyclic

/--
info: 'TopComb.Smith.mem_quotient_quotient_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.mem_quotient_quotient_iff

/--
info: 'TopComb.Smith.quotient_isModHomologyDisk_of_card_eq_prime' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotient_isModHomologyDisk_of_card_eq_prime

/--
info: 'TopComb.Smith.quotient_isModHomologyDisk_of_isPGroup' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotient_isModHomologyDisk_of_isPGroup

/--
info: 'TopComb.Smith.quotient_isModHomologyDisk' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotient_isModHomologyDisk

/--
info: 'TopComb.Smith.isModHomologyDisk_of_isAcyclic' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isModHomologyDisk_of_isAcyclic

/--
info: 'TopComb.Smith.isAcyclic_zmod_of_isAcyclic_int' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isAcyclic_zmod_of_isAcyclic_int

/--
info: 'TopComb.Smith.surjective_nsmul_of_prime' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.surjective_nsmul_of_prime

/--
info: 'TopComb.Smith.quotient_reducedAcyclic_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotient_reducedAcyclic_zero

/--
info: 'TopComb.Smith.isAcyclic_quotient' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isAcyclic_quotient

/--
info: 'TopComb.Smith.quotient_subsingleton_homology_of_card_eq_prime' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotient_subsingleton_homology_of_card_eq_prime

/--
info: 'TopComb.Smith.quotient_subsingleton_homology_of_subgroup' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotient_subsingleton_homology_of_subgroup

/--
info: 'TopComb.Smith.quotient_subsingleton_homology_int' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotient_subsingleton_homology_int
