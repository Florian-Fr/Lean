module

import TopComb.BurnsideRing.BlockIdempotents
import TopComb.BurnsideRing.StableElements

/-!
# Axiom audit for the p-local splitting of the Burnside ring

T. tom Dieck, *Transformation Groups*, IV (10.14)–(10.15).
-/

#check TopComb.BurnsideRing.ext_pMark
/--
info: 'TopComb.BurnsideRing.ext_pMark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ext_pMark

#check TopComb.BurnsideRing.pMark_blockIdempotent_eq_one
/--
info: 'TopComb.BurnsideRing.pMark_blockIdempotent_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pMark_blockIdempotent_eq_one

#check TopComb.BurnsideRing.pMark_blockIdempotent_eq_zero
/--
info: 'TopComb.BurnsideRing.pMark_blockIdempotent_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pMark_blockIdempotent_eq_zero

#check TopComb.BurnsideRing.isIdempotentElem_blockIdempotent
/--
info: 'TopComb.BurnsideRing.isIdempotentElem_blockIdempotent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isIdempotentElem_blockIdempotent

#check TopComb.BurnsideRing.blockIdempotent_mul_eq_zero
/--
info: 'TopComb.BurnsideRing.blockIdempotent_mul_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.blockIdempotent_mul_eq_zero

#check TopComb.BurnsideRing.sum_blockIdempotent
/--
info: 'TopComb.BurnsideRing.sum_blockIdempotent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sum_blockIdempotent

#check TopComb.BurnsideRing.blockIdeal_mul_map_familyIdeal
/--
info: 'TopComb.BurnsideRing.blockIdeal_mul_map_familyIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.blockIdeal_mul_map_familyIdeal

#check TopComb.BurnsideRing.isLocalizedModule_quotientToBlock
/--
info: 'TopComb.BurnsideRing.isLocalizedModule_quotientToBlock' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isLocalizedModule_quotientToBlock

#check TopComb.BurnsideRing.familyQuotientBlockEquiv
/--
info: 'TopComb.BurnsideRing.familyQuotientBlockEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.familyQuotientBlockEquiv

#check TopComb.BurnsideRing.pMark_residualFixed
/--
info: 'TopComb.BurnsideRing.pMark_residualFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pMark_residualFixed

#check TopComb.BurnsideRing.mem_stableSubring_iff
/--
info: 'TopComb.BurnsideRing.mem_stableSubring_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mem_stableSubring_iff

#check TopComb.BurnsideRing.mem_stableSubring_iff_fraction
/--
info: 'TopComb.BurnsideRing.mem_stableSubring_iff_fraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mem_stableSubring_iff_fraction

#check TopComb.BurnsideRing.exists_stableComponent_lift
/--
info: 'TopComb.BurnsideRing.exists_stableComponent_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_stableComponent_lift

#check TopComb.BurnsideRing.stableProductEquiv
/--
info: 'TopComb.BurnsideRing.stableProductEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.stableProductEquiv

#check TopComb.BurnsideRing.stableProductEquiv_apply
/--
info: 'TopComb.BurnsideRing.stableProductEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.stableProductEquiv_apply
