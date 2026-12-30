module

import TopComb.MergeTrees.Combinatorial
import TopComb.MergeTrees.DeathSwap

/-! # Axiom audit: merge trees, the Elder rule and the tree realization number

Main results of `TopComb.MergeTrees.Barcode`, `Tree`, `Realization`, `RealizationNumber`,
`Combinatorial` and `DeathSwap` (arXiv:2107.11212 and arXiv:2010.11620). Each `#print axioms`
is guarded to list at most Lean's three standard axioms.
-/

#check @TopComb.MergeTrees.MergeTree.exists_strictBarcode_of_isGeneric
/--
info: 'TopComb.MergeTrees.MergeTree.exists_strictBarcode_of_isGeneric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.MergeTree.exists_strictBarcode_of_isGeneric

#check @TopComb.MergeTrees.HTree.Iso.barcode_eq
/--
info: 'TopComb.MergeTrees.HTree.Iso.barcode_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.HTree.Iso.barcode_eq

#check @TopComb.MergeTrees.HTree.card_barcode
/--
info: 'TopComb.MergeTrees.HTree.card_barcode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.HTree.card_barcode

#check @TopComb.MergeTrees.HTree.fst_mem_leaves_of_mem_barcode
/--
info: 'TopComb.MergeTrees.HTree.fst_mem_leaves_of_mem_barcode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.HTree.fst_mem_leaves_of_mem_barcode

#check @TopComb.MergeTrees.HTree.snd_mem_nodes_of_mem_finiteBars
/--
info: 'TopComb.MergeTrees.HTree.snd_mem_nodes_of_mem_finiteBars' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.HTree.snd_mem_nodes_of_mem_finiteBars

#check @TopComb.MergeTrees.realizationNumber_eq_card
/--
info: 'TopComb.MergeTrees.realizationNumber_eq_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.realizationNumber_eq_card

#check @TopComb.MergeTrees.StrictBarcode.index_eq_card
/--
info: 'TopComb.MergeTrees.StrictBarcode.index_eq_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.StrictBarcode.index_eq_card

#check @TopComb.MergeTrees.StrictBarcode.index_succ_eq_leftInv
/--
info: 'TopComb.MergeTrees.StrictBarcode.index_succ_eq_leftInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.StrictBarcode.index_succ_eq_leftInv

#check @TopComb.MergeTrees.StrictBarcode.leftInvVector_eq_index
/--
info: 'TopComb.MergeTrees.StrictBarcode.leftInvVector_eq_index' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.StrictBarcode.leftInvVector_eq_index

#check @TopComb.MergeTrees.StrictBarcode.combEquiv_iff
/--
info: 'TopComb.MergeTrees.StrictBarcode.combEquiv_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.StrictBarcode.combEquiv_iff

#check @TopComb.MergeTrees.StrictBarcode.permType_standard
/--
info: 'TopComb.MergeTrees.StrictBarcode.permType_standard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.StrictBarcode.permType_standard

#check @TopComb.MergeTrees.StrictBarcode.permType_smul
/--
info: 'TopComb.MergeTrees.StrictBarcode.permType_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.StrictBarcode.permType_smul

#check @TopComb.MergeTrees.StrictBarcode.birth_add_strictMono
/--
info: 'TopComb.MergeTrees.StrictBarcode.birth_add_strictMono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.StrictBarcode.birth_add_strictMono

#check @TopComb.MergeTrees.StrictBarcode.permType_convexComb
/--
info: 'TopComb.MergeTrees.StrictBarcode.permType_convexComb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.StrictBarcode.permType_convexComb

#check @TopComb.MergeTrees.realizationNumber_succ
/--
info: 'TopComb.MergeTrees.realizationNumber_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.realizationNumber_succ

#check @TopComb.MergeTrees.realizationNumber_eq_mul_card
/--
info: 'TopComb.MergeTrees.realizationNumber_eq_mul_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.realizationNumber_eq_mul_card

#check @TopComb.MergeTrees.realizationNumber_eq_prod_index
/--
info: 'TopComb.MergeTrees.realizationNumber_eq_prod_index' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.realizationNumber_eq_prod_index

#check @TopComb.MergeTrees.realizationNumber_eq_permRealization
/--
info: 'TopComb.MergeTrees.realizationNumber_eq_permRealization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.realizationNumber_eq_permRealization

#check @TopComb.MergeTrees.realizationNumber_eq_prod_leftInvVector
/--
info: 'TopComb.MergeTrees.realizationNumber_eq_prod_leftInvVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.realizationNumber_eq_prod_leftInvVector

#check @TopComb.MergeTrees.realizationNumber_eq_of_combEquiv
/--
info: 'TopComb.MergeTrees.realizationNumber_eq_of_combEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.realizationNumber_eq_of_combEquiv

#check @TopComb.MergeTrees.realizationNumber_standard
/--
info: 'TopComb.MergeTrees.realizationNumber_standard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.realizationNumber_standard

#check @TopComb.MergeTrees.realizationNumber_pos
/--
info: 'TopComb.MergeTrees.realizationNumber_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.realizationNumber_pos

#check @TopComb.MergeTrees.leftInvVector_example32
/--
info: 'TopComb.MergeTrees.leftInvVector_example32' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.leftInvVector_example32

#check @TopComb.MergeTrees.StrictBarcode.IsDeathSwap.index_of_isDeathSwap_of_ne
/--
info: 'TopComb.MergeTrees.StrictBarcode.IsDeathSwap.index_of_isDeathSwap_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.StrictBarcode.IsDeathSwap.index_of_isDeathSwap_of_ne

#check @TopComb.MergeTrees.StrictBarcode.IsDeathSwap.index_of_isDeathSwap_of_lt
/--
info: 'TopComb.MergeTrees.StrictBarcode.IsDeathSwap.index_of_isDeathSwap_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.StrictBarcode.IsDeathSwap.index_of_isDeathSwap_of_lt

#check @TopComb.MergeTrees.StrictBarcode.IsDeathSwap.index_of_isDeathSwap_of_gt
/--
info: 'TopComb.MergeTrees.StrictBarcode.IsDeathSwap.index_of_isDeathSwap_of_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.StrictBarcode.IsDeathSwap.index_of_isDeathSwap_of_gt

#check @TopComb.MergeTrees.StrictBarcode.IsDeathSwap.realizationNumber_of_isDeathSwap_of_lt
/--
info: 'TopComb.MergeTrees.StrictBarcode.IsDeathSwap.realizationNumber_of_isDeathSwap_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.StrictBarcode.IsDeathSwap.realizationNumber_of_isDeathSwap_of_lt

#check @TopComb.MergeTrees.StrictBarcode.IsDeathSwap.realizationNumber_of_isDeathSwap_of_gt
/--
info: 'TopComb.MergeTrees.StrictBarcode.IsDeathSwap.realizationNumber_of_isDeathSwap_of_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.StrictBarcode.IsDeathSwap.realizationNumber_of_isDeathSwap_of_gt

#check @TopComb.MergeTrees.combEquiv_of_combType_eq
/--
info: 'TopComb.MergeTrees.combEquiv_of_combType_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.combEquiv_of_combType_eq

#check @TopComb.MergeTrees.combTypes_eq_iff
/--
info: 'TopComb.MergeTrees.combTypes_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.combTypes_eq_iff

#check @TopComb.MergeTrees.card_combTypes
/--
info: 'TopComb.MergeTrees.card_combTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.card_combTypes

#check @TopComb.MergeTrees.card_combClassesOfType
/--
info: 'TopComb.MergeTrees.card_combClassesOfType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.card_combClassesOfType

#check @TopComb.MergeTrees.HTree.combEquivDef_iff
/--
info: 'TopComb.MergeTrees.HTree.combEquivDef_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.HTree.combEquivDef_iff

#check @TopComb.MergeTrees.MergeTree.combEquiv_mk_iff
/--
info: 'TopComb.MergeTrees.MergeTree.combEquiv_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.MergeTree.combEquiv_mk_iff

#check @TopComb.MergeTrees.permRealization_swap_mul
/--
info: 'TopComb.MergeTrees.permRealization_swap_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.permRealization_swap_mul

#check @TopComb.MergeTrees.inversions_swap_mul
/--
info: 'TopComb.MergeTrees.inversions_swap_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.inversions_swap_mul

#check @TopComb.MergeTrees.permRealization_lt_of_leftWeakLT
/--
info: 'TopComb.MergeTrees.permRealization_lt_of_leftWeakLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.permRealization_lt_of_leftWeakLT

#check @TopComb.MergeTrees.exists_inversions_lt_of_permRealization_eq
/--
info: 'TopComb.MergeTrees.exists_inversions_lt_of_permRealization_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.exists_inversions_lt_of_permRealization_eq
