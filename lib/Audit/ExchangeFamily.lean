module

import TopComb.Combinatorics.ExchangeFamily
import TopComb.Combinatorics.ExchangeFamilyConstruction
import TopComb.Combinatorics.ExchangeFamilyUpper

/-! # Axiom audit: families of finite sets with an exchange property -/

#check TopComb.exists_mem_card_eq_of_weakExchange
/--
info: 'TopComb.exists_mem_card_eq_of_weakExchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_card_eq_of_weakExchange

#check TopComb.exists_mem_card_eq_round_sqrt
/--
info: 'TopComb.exists_mem_card_eq_round_sqrt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_card_eq_round_sqrt

#check TopComb.choose_le_card_mul_choose
/--
info: 'TopComb.choose_le_card_mul_choose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.choose_le_card_mul_choose

#check TopComb.pow_le_card_mul_pow_of_weakExchange
/--
info: 'TopComb.pow_le_card_mul_pow_of_weakExchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pow_le_card_mul_pow_of_weakExchange

#check TopComb.exp_le_card_of_weakExchange
/--
info: 'TopComb.exp_le_card_of_weakExchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exp_le_card_of_weakExchange

#check TopComb.exp_le_card_of_weakExchange'
/--
info: 'TopComb.exp_le_card_of_weakExchange'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exp_le_card_of_weakExchange'

#check TopComb.pow_le_card_mul_pow_of_strongExchange
/--
info: 'TopComb.pow_le_card_mul_pow_of_strongExchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pow_le_card_mul_pow_of_strongExchange

#check TopComb.eventually_rpow_le_card_of_strongExchange
/--
info: 'TopComb.eventually_rpow_le_card_of_strongExchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_rpow_le_card_of_strongExchange

#check TopComb.HasSwapExchange.hasExchange
/--
info: 'TopComb.HasSwapExchange.hasExchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasSwapExchange.hasExchange

#check TopComb.HasExchange.hasWeakExchange
/--
info: 'TopComb.HasExchange.hasWeakExchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasExchange.hasWeakExchange

#check TopComb.exists_exchange_card_le_round_sqrt
/--
info: 'TopComb.exists_exchange_card_le_round_sqrt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_exchange_card_le_round_sqrt

#check TopComb.oneLargePart_hasSwapExchange
/--
info: 'TopComb.oneLargePart_hasSwapExchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oneLargePart_hasSwapExchange

#check TopComb.card_oneLargePart_le
/--
info: 'TopComb.card_oneLargePart_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_oneLargePart_le

#check TopComb.firstPartLarge_hasExchange
/--
info: 'TopComb.firstPartLarge_hasExchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.firstPartLarge_hasExchange

#check TopComb.dyadicProfile_exchange
/--
info: 'TopComb.dyadicProfile_exchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dyadicProfile_exchange

#check TopComb.exists_strongExchange_card_le
/--
info: 'TopComb.exists_strongExchange_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_strongExchange_card_le

#check TopComb.exists_swapExchange_card_le
/--
info: 'TopComb.exists_swapExchange_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_swapExchange_card_le

#check TopComb.eventually_exists_swapExchange_card_le
/--
info: 'TopComb.eventually_exists_swapExchange_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_exists_swapExchange_card_le

#check TopComb.eventually_exists_strongExchange_card_le
/--
info: 'TopComb.eventually_exists_strongExchange_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_exists_strongExchange_card_le
