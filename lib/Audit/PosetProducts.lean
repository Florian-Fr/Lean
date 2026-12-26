module

import TopComb.PosetProducts.ChainSupremum
import TopComb.PosetProducts.EquivariantFiber
import TopComb.PosetProducts.JoinKunneth
import TopComb.PosetProducts.Overview
import TopComb.PosetProducts.ProductHomology

/-! Joins, ordinal sums, products, Segre products and Rees products of posets. -/

#check TopComb.PosetProducts.exists_redHomJoinEquiv
/--
info: 'TopComb.PosetProducts.exists_redHomJoinEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.exists_redHomJoinEquiv

#check TopComb.PosetProducts.joinKunnethShortComplex_shortExact
/--
info: 'TopComb.PosetProducts.joinKunnethShortComplex_shortExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.joinKunnethShortComplex_shortExact

#check TopComb.PosetProducts.nonempty_joinKunnethShortComplex_splitting
/--
info: 'TopComb.PosetProducts.nonempty_joinKunnethShortComplex_splitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.nonempty_joinKunnethShortComplex_splitting

#check TopComb.PosetProducts.nonempty_simplicialRedHom_join_equiv
/--
info: 'TopComb.PosetProducts.nonempty_simplicialRedHom_join_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.nonempty_simplicialRedHom_join_equiv

#check TopComb.PosetProducts.finrank_simplicialRedHom_join
/--
info: 'TopComb.PosetProducts.finrank_simplicialRedHom_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.finrank_simplicialRedHom_join

#check TopComb.PosetProducts.nonempty_simplicialRedHom_suspension_equiv
/--
info: 'TopComb.PosetProducts.nonempty_simplicialRedHom_suspension_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.nonempty_simplicialRedHom_suspension_equiv

#check TopComb.PosetProducts.nonempty_simplicialRedHom_sumLex_equiv
/--
info: 'TopComb.PosetProducts.nonempty_simplicialRedHom_sumLex_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.nonempty_simplicialRedHom_sumLex_equiv

#check TopComb.PosetProducts.nonempty_simplicialRedHom_prod_ne_bot_equiv
/--
info: 'TopComb.PosetProducts.nonempty_simplicialRedHom_prod_ne_bot_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.nonempty_simplicialRedHom_prod_ne_bot_equiv

#check TopComb.PosetProducts.nonempty_homotopyEquiv_suspension_join_Ioo
/--
info: 'TopComb.PosetProducts.nonempty_homotopyEquiv_suspension_join_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.nonempty_homotopyEquiv_suspension_join_Ioo

#check TopComb.PosetProducts.nonempty_simplicialRedHom_prod_Ioo_equiv
/--
info: 'TopComb.PosetProducts.nonempty_simplicialRedHom_prod_Ioo_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.nonempty_simplicialRedHom_prod_Ioo_equiv

#check TopComb.PosetProducts.isConnBelow_orderComplex_prod_Ioo
/--
info: 'TopComb.PosetProducts.isConnBelow_orderComplex_prod_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.isConnBelow_orderComplex_prod_Ioo

#check TopComb.PosetProducts.isAcyclicBelow_orderComplex_prod_Ioo
/--
info: 'TopComb.PosetProducts.isAcyclicBelow_orderComplex_prod_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.isAcyclicBelow_orderComplex_prod_Ioo

#check TopComb.PosetProducts.finrank_simplicialRedHom_prod_Ioo
/--
info: 'TopComb.PosetProducts.finrank_simplicialRedHom_prod_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.finrank_simplicialRedHom_prod_Ioo

#check TopComb.PosetProducts.sameConnectivity_of_isLUB
/--
info: 'TopComb.PosetProducts.sameConnectivity_of_isLUB' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.sameConnectivity_of_isLUB

#check TopComb.PosetProducts.nonempty_homotopyEquiv_of_isLUB
/--
info: 'TopComb.PosetProducts.nonempty_homotopyEquiv_of_isLUB' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.nonempty_homotopyEquiv_of_isLUB

#check TopComb.PosetProducts.isCohenMacaulay_orderComplex_prod
/--
info: 'TopComb.PosetProducts.isCohenMacaulay_orderComplex_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.isCohenMacaulay_orderComplex_prod

#check TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_prod_of_contractibleSpace
/--
info: 'TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_prod_of_contractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_prod_of_contractibleSpace

#check TopComb.PosetProducts.isCohenMacaulay_orderComplex_Ioo_iff
/--
info: 'TopComb.PosetProducts.isCohenMacaulay_orderComplex_Ioo_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.isCohenMacaulay_orderComplex_Ioo_iff

#check TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_Ioo_iff
/--
info: 'TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_Ioo_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_Ioo_iff

#check TopComb.PosetProducts.isCohenMacaulay_orderComplex_prod_Ioo_iff
/--
info: 'TopComb.PosetProducts.isCohenMacaulay_orderComplex_prod_Ioo_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.isCohenMacaulay_orderComplex_prod_Ioo_iff

#check TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_prod_Ioo_iff
/--
info: 'TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_prod_Ioo_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_prod_Ioo_iff

#check TopComb.PosetProducts.isCohenMacaulay_orderComplex_face
/--
info: 'TopComb.PosetProducts.isCohenMacaulay_orderComplex_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.isCohenMacaulay_orderComplex_face

#check TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_face
/--
info: 'TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_face

#check TopComb.PosetProducts.isCohenMacaulay_orderComplex_segreProduct_of_image_eq
/--
info: 'TopComb.PosetProducts.isCohenMacaulay_orderComplex_segreProduct_of_image_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.isCohenMacaulay_orderComplex_segreProduct_of_image_eq

#check TopComb.PosetProducts.isCohenMacaulay_orderComplex_segreProduct
/--
info: 'TopComb.PosetProducts.isCohenMacaulay_orderComplex_segreProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.isCohenMacaulay_orderComplex_segreProduct

#check TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_segreProduct
/--
info: 'TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_segreProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_segreProduct

#check TopComb.PosetProducts.reesIso
/--
info: 'TopComb.PosetProducts.reesIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.reesIso

#check TopComb.PosetProducts.isCohenMacaulay_orderComplex_reesProduct
/--
info: 'TopComb.PosetProducts.isCohenMacaulay_orderComplex_reesProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.isCohenMacaulay_orderComplex_reesProduct

#check TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_reesProduct
/--
info: 'TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_reesProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_reesProduct

#check TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_booleanRees
/--
info: 'TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_booleanRees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_booleanRees

#check TopComb.PosetProducts.reducedEulerChar_booleanRees
/--
info: 'TopComb.PosetProducts.reducedEulerChar_booleanRees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.reducedEulerChar_booleanRees

#check TopComb.PosetProducts.nonempty_homotopyEquiv_sphereBouquet_booleanRees
/--
info: 'TopComb.PosetProducts.nonempty_homotopyEquiv_sphereBouquet_booleanRees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.nonempty_homotopyEquiv_sphereBouquet_booleanRees

#check TopComb.PosetProducts.finrank_simplicialRedHom_booleanRees
/--
info: 'TopComb.PosetProducts.finrank_simplicialRedHom_booleanRees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.finrank_simplicialRedHom_booleanRees

#check TopComb.PosetProducts.reducedEulerChar_eq_sum_Iio
/--
info: 'TopComb.PosetProducts.reducedEulerChar_eq_sum_Iio' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.reducedEulerChar_eq_sum_Iio

#check TopComb.PosetProducts.reducedEulerChar_sumLex
/--
info: 'TopComb.PosetProducts.reducedEulerChar_sumLex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.reducedEulerChar_sumLex

#check TopComb.PosetProducts.reducedEulerChar_eq_sub_sum_fibers
/--
info: 'TopComb.PosetProducts.reducedEulerChar_eq_sub_sum_fibers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.reducedEulerChar_eq_sub_sum_fibers

#check TopComb.PosetProducts.reducedEulerChar_fixed_eq
/--
info: 'TopComb.PosetProducts.reducedEulerChar_fixed_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.reducedEulerChar_fixed_eq

#check TopComb.PosetProducts.sum_character_eq_add_sum_fiberSum
/--
info: 'TopComb.PosetProducts.sum_character_eq_add_sum_fiberSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.sum_character_eq_add_sum_fiberSum

#check TopComb.PosetProducts.character_eq_add_sum_fiberSum
/--
info: 'TopComb.PosetProducts.character_eq_add_sum_fiberSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.character_eq_add_sum_fiberSum

#check TopComb.PosetProducts.nonempty_equiv_directSum_inducedFiberRep
/--
info: 'TopComb.PosetProducts.nonempty_equiv_directSum_inducedFiberRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.nonempty_equiv_directSum_inducedFiberRep

#check TopComb.PosetProducts.nonempty_equiv_directSum_inducedFiberRep_of_isCohenMacaulay
/--
info: 'TopComb.PosetProducts.nonempty_equiv_directSum_inducedFiberRep_of_isCohenMacaulay' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetProducts.nonempty_equiv_directSum_inducedFiberRep_of_isCohenMacaulay
