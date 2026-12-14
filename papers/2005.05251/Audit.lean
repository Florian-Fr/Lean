import BeyondPrimePowers
import TopComb.Volovikov.FreeRepresentation

/-!
# Statement and axiom audit for arXiv:2005.05251

The definitions of the package, its results, and the library results it cites for Lemmas 2.1,
2.2, Theorem 2.3 and the iterated join depend only on Lean's three standard axioms.
-/

#check BeyondPrimePowers.IsShiftInvariant
#check BeyondPrimePowers.IsIndependent
#check BeyondPrimePowers.joinCoords
#check BeyondPrimePowers.DiagonalProperty
#check BeyondPrimePowers.Theorem11
#check BeyondPrimePowers.Conjecture_6_3
#check BeyondPrimePowers.IsKnownCase
#check BeyondPrimePowers.linStablePre
#check BeyondPrimePowers.cycStablePre

#check BeyondPrimePowers.corollary_2_4
/--
info: 'BeyondPrimePowers.corollary_2_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.corollary_2_4

#check BeyondPrimePowers.diagonalProperty_of_isConnBelow
/--
info: 'BeyondPrimePowers.diagonalProperty_of_isConnBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.diagonalProperty_of_isConnBelow

#check BeyondPrimePowers.theorem_3_1
/--
info: 'BeyondPrimePowers.theorem_3_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_3_1

#check BeyondPrimePowers.theorem_1_1_of_isPrimePow
/--
info: 'BeyondPrimePowers.theorem_1_1_of_isPrimePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_1_1_of_isPrimePow

#check BeyondPrimePowers.theorem_1_1_of_isPrimePow_succ
/--
info: 'BeyondPrimePowers.theorem_1_1_of_isPrimePow_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_1_1_of_isPrimePow_succ

#check BeyondPrimePowers.theorem_1_1_of_prime
/--
info: 'BeyondPrimePowers.theorem_1_1_of_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_1_1_of_prime

#check BeyondPrimePowers.theorem_1_1_of_isKnownCase
/--
info: 'BeyondPrimePowers.theorem_1_1_of_isKnownCase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_1_1_of_isKnownCase

#check BeyondPrimePowers.isKnownCase_of_le_33
/--
info: 'BeyondPrimePowers.isKnownCase_of_le_33' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.isKnownCase_of_le_33

#check BeyondPrimePowers.theorem_1_1_of_le_33
/--
info: 'BeyondPrimePowers.theorem_1_1_of_le_33' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_1_1_of_le_33

#check BeyondPrimePowers.lemma_4_1
/--
info: 'BeyondPrimePowers.lemma_4_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.lemma_4_1

#check BeyondPrimePowers.remark_4_2
/--
info: 'BeyondPrimePowers.remark_4_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.remark_4_2

#check BeyondPrimePowers.theorem_4_3
/--
info: 'BeyondPrimePowers.theorem_4_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_4_3

#check BeyondPrimePowers.exists_disjoint_shift
/--
info: 'BeyondPrimePowers.exists_disjoint_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.exists_disjoint_shift

#check BeyondPrimePowers.corollary_4_4
/--
info: 'BeyondPrimePowers.corollary_4_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.corollary_4_4

#check BeyondPrimePowers.theorem_4_5_le
/--
info: 'BeyondPrimePowers.theorem_4_5_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_4_5_le

#check BeyondPrimePowers.linStablePre_add
/--
info: 'BeyondPrimePowers.linStablePre_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.linStablePre_add

#check BeyondPrimePowers.linStablePre_eq_bot_or_isConnBelow
/--
info: 'BeyondPrimePowers.linStablePre_eq_bot_or_isConnBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.linStablePre_eq_bot_or_isConnBelow

#check BeyondPrimePowers.claim_5_2
/--
info: 'BeyondPrimePowers.claim_5_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.claim_5_2

#check BeyondPrimePowers.exists_stable_superset_card
/--
info: 'BeyondPrimePowers.exists_stable_superset_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.exists_stable_superset_card

#check BeyondPrimePowers.corollary_5_3
/--
info: 'BeyondPrimePowers.corollary_5_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.corollary_5_3

#check BeyondPrimePowers.claim_5_6
/--
info: 'BeyondPrimePowers.claim_5_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.claim_5_6

#check BeyondPrimePowers.theorem_6_1_of
/--
info: 'BeyondPrimePowers.theorem_6_1_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_6_1_of

#check BeyondPrimePowers.theorem_6_1
/--
info: 'BeyondPrimePowers.theorem_6_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_6_1

#check BeyondPrimePowers.theorem_6_2_of
/--
info: 'BeyondPrimePowers.theorem_6_2_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_6_2_of

#check BeyondPrimePowers.theorem_6_2
/--
info: 'BeyondPrimePowers.theorem_6_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_6_2

#check TopComb.isConnBelow_join
/--
info: 'TopComb.isConnBelow_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_join

#check TopComb.isConnBelow_poly_sup
/--
info: 'TopComb.isConnBelow_poly_sup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_poly_sup

#check TopComb.exists_eq_zero_of_freeRepresentation
/--
info: 'TopComb.exists_eq_zero_of_freeRepresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_zero_of_freeRepresentation

#check TopComb.isConnBelow_iJoin_const
/--
info: 'TopComb.isConnBelow_iJoin_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_iJoin_const

#check TopComb.exists_imagesMeet_of_cyclic
/--
info: 'TopComb.exists_imagesMeet_of_cyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_imagesMeet_of_cyclic
