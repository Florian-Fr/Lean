module

import TopComb.Smith.QuotientVanishing

/-!
# Axiom audit for Theorem III.5.5

Vanishing homology of orbit spaces (Bredon, Theorem III.5.5; `Smith/QuotientVanishing.lean`).
Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Smith.ChainVanishing
#check @TopComb.Smith.qzVertices

/--
info: 'TopComb.Smith.subsingleton_homology_restrict_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subsingleton_homology_restrict_iff

/--
info: 'TopComb.Smith.chainVanishing_qzVertices' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.chainVanishing_qzVertices

/--
info: 'TopComb.Smith.isoGroup_le_of_mem_face' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isoGroup_le_of_mem_face

/--
info: 'TopComb.Smith.isRegularAction_restrict' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isRegularAction_restrict

/--
info: 'TopComb.Smith.qzQuotientEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.qzQuotientEquiv

/--
info: 'TopComb.Smith.mem_preQuotient_restrict_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.mem_preQuotient_restrict_iff

/--
info: 'TopComb.Smith.relChainComplexQuotientQuotientIsoRel' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relChainComplexQuotientQuotientIsoRel

/--
info: 'TopComb.Smith.quotient_subsingleton_homology_of_isPGroup' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotient_subsingleton_homology_of_isPGroup

/--
info: 'TopComb.Smith.quotient_subsingleton_homology_of_pSubgroups' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotient_subsingleton_homology_of_pSubgroups

/--
info: 'TopComb.Smith.quotient_subsingleton_homology_int_of_pSubgroups' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotient_subsingleton_homology_int_of_pSubgroups
