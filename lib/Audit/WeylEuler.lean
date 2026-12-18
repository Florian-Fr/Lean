module

import TopComb.CompactLie.WeylMorse
import TopComb.CompactLie.WeylEuler

/-! # Axiom audit of the library: the Euler characteristics of `G/T` and `G/N(T)`

Prints the statements of `TopComb.CompactLie.WeylMorse` and `TopComb.CompactLie.WeylEuler`
(the Morse function `gT ↦ B(Ad g X, X)` on `G/T`, `χ(G/T) = ord(N(T)/T)` and `χ(G/N(T)) = 1`,
Proposition 0.6.3 of Bredon's *Introduction to Compact Transformation Groups*) and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/WeylEuler.lean`. -/

#check TopComb.even_finrank_of_skew_of_injective
/-- info: 'TopComb.even_finrank_of_skew_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.even_finrank_of_skew_of_injective

#check TopComb.even_sigNeg_of_skew_comp
/-- info: 'TopComb.even_sigNeg_of_skew_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.even_sigNeg_of_skew_comp

#check TopComb.exists_forall_commute_lieExp
/-- info: 'TopComb.exists_forall_commute_lieExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_commute_lieExp

#check TopComb.mem_of_lie_eq_zero
/-- info: 'TopComb.mem_of_lie_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_of_lie_eq_zero

#check TopComb.mem_normalizer_of_Ad_eq
/-- info: 'TopComb.mem_normalizer_of_Ad_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalizer_of_Ad_eq

#check TopComb.mem_normalizer_of_Ad_inv_mem
/-- info: 'TopComb.mem_normalizer_of_Ad_inv_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalizer_of_Ad_inv_mem

#check TopComb.mem_of_lie_Ad_eq_zero
/-- info: 'TopComb.mem_of_lie_Ad_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_of_lie_Ad_eq_zero

#check TopComb.even_sigNeg_neg_lie_lie
/-- info: 'TopComb.even_sigNeg_neg_lie_lie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.even_sigNeg_neg_lie_lie

#check TopComb.finiteDimensional_lieAlgebra
/-- info: 'TopComb.finiteDimensional_lieAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteDimensional_lieAlgebra

#check TopComb.cosetExp
/-- info: 'TopComb.cosetExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetExp

#check TopComb.cosetExp_zero
/-- info: 'TopComb.cosetExp_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetExp_zero

#check TopComb.contMDiff_cosetExp
/-- info: 'TopComb.contMDiff_cosetExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_cosetExp

#check TopComb.isRegularPoint_cosetExp
/-- info: 'TopComb.isRegularPoint_cosetExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isRegularPoint_cosetExp

#check TopComb.mfderiv_cosetExp_apply_eq_zero
/-- info: 'TopComb.mfderiv_cosetExp_apply_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_cosetExp_apply_eq_zero

#check TopComb.weylHeight
/-- info: 'TopComb.weylHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylHeight

#check TopComb.weylHeight_mk
/-- info: 'TopComb.weylHeight_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylHeight_mk

#check TopComb.contMDiff_weylHeight
/-- info: 'TopComb.contMDiff_weylHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_weylHeight

#check TopComb.mk_mem_criticalPoints_weylHeight_iff
/-- info: 'TopComb.mk_mem_criticalPoints_weylHeight_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_criticalPoints_weylHeight_iff

#check TopComb.isManifoldNondegenerateCriticalPoint_weylHeight
/-- info: 'TopComb.isManifoldNondegenerateCriticalPoint_weylHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldNondegenerateCriticalPoint_weylHeight

#check TopComb.even_manifoldMorseIndex_weylHeight
/-- info: 'TopComb.even_manifoldMorseIndex_weylHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.even_manifoldMorseIndex_weylHeight

#check TopComb.isMorse_weylHeight
/-- info: 'TopComb.isMorse_weylHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMorse_weylHeight

#check TopComb.weylCosetMap
/-- info: 'TopComb.weylCosetMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylCosetMap

#check TopComb.weylCosetMap_mk
/-- info: 'TopComb.weylCosetMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylCosetMap_mk

#check TopComb.injective_weylCosetMap
/-- info: 'TopComb.injective_weylCosetMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_weylCosetMap

#check TopComb.range_weylCosetMap
/-- info: 'TopComb.range_weylCosetMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_weylCosetMap

#check TopComb.card_preimage_quotientMapOfLE_normalizer
/-- info: 'TopComb.card_preimage_quotientMapOfLE_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_preimage_quotientMapOfLE_normalizer

#check TopComb.exists_isMorse_quotient_maximalTorus
/-- info: 'TopComb.exists_isMorse_quotient_maximalTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isMorse_quotient_maximalTorus

#check TopComb.finiteCWType_quotient
/-- info: 'TopComb.finiteCWType_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteCWType_quotient

#check TopComb.isClosed_of_isMaximalTorus
/-- info: 'TopComb.isClosed_of_isMaximalTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_of_isMaximalTorus

#check TopComb.eulerChar_quotient_maximalTorus
/-- info: 'TopComb.eulerChar_quotient_maximalTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_quotient_maximalTorus

#check TopComb.isClosed_normalizer_of_isMaximalTorus
/-- info: 'TopComb.isClosed_normalizer_of_isMaximalTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_normalizer_of_isMaximalTorus

#check TopComb.isCoveringMap_quotientMapOfLE_normalizer
/-- info: 'TopComb.isCoveringMap_quotientMapOfLE_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCoveringMap_quotientMapOfLE_normalizer

#check TopComb.eulerChar_quotient_normalizer
/-- info: 'TopComb.eulerChar_quotient_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_quotient_normalizer
