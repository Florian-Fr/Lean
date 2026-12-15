module

import TopComb.Index.DeletedProductTest
import TopComb.Index.CrosspolytopeHomeomorph
import TopComb.Index.EuclideanDeletedJoin
import TopComb.Index.FreeComplexIndex
import TopComb.Index.QuotientJoinIndex

/-! # Axiom audit of the library: deleted products, deleted joins and free complexes

Prints the principal statements of `TopComb/Index/DeletedProductTest.lean`,
`TopComb/Index/CrosspolytopeHomeomorph.lean`, `TopComb/Index/EuclideanDeletedJoin.lean` and
`TopComb/Index/FreeComplexIndex.lean` and `TopComb/Index/QuotientJoinIndex.lean` (Proposition
5.3.2(iii), (v), Proposition 5.4.1, Corollary 5.5.3 and Lemma 5.5.4 of J. Matoušek, *Using the
Borsuk–Ulam Theorem*) and checks that each depends on
no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/DeletedProductJoin.lean`. -/

#check TopComb.Z2.indexLE_deletedProduct
/-- info: 'TopComb.Z2.indexLE_deletedProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.indexLE_deletedProduct

#check TopComb.Z2.exists_disjoint_supp_eq_of_le_ind
/-- info: 'TopComb.Z2.exists_disjoint_supp_eq_of_le_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.exists_disjoint_supp_eq_of_le_ind

#check TopComb.Z2.not_injective_of_le_ind
/-- info: 'TopComb.Z2.not_injective_of_le_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.not_injective_of_le_ind

#check TopComb.Z2.deletedJoinHomeomorph
/-- info: 'TopComb.Z2.deletedJoinHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.deletedJoinHomeomorph

#check TopComb.Z2.deletedJoinHomeomorph_smul
/-- info: 'TopComb.Z2.deletedJoinHomeomorph_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.deletedJoinHomeomorph_smul

#check TopComb.Z2.indexLE_euclideanDeletedJoin
/-- info: 'TopComb.Z2.indexLE_euclideanDeletedJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.indexLE_euclideanDeletedJoin

#check TopComb.Z2.ind_euclideanDeletedJoin_le
/-- info: 'TopComb.Z2.ind_euclideanDeletedJoin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ind_euclideanDeletedJoin_le

#check TopComb.Z2.euclideanDeletedJoinToSphere
/-- info: 'TopComb.Z2.euclideanDeletedJoinToSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.euclideanDeletedJoinToSphere

#check TopComb.Z2.neg_one_smul_not_mem_of_isFreeAction
/-- info: 'TopComb.Z2.neg_one_smul_not_mem_of_isFreeAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.neg_one_smul_not_mem_of_isFreeAction

#check TopComb.Z2.indexLE_realization_of_isFreeAction
/-- info: 'TopComb.Z2.indexLE_realization_of_isFreeAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.indexLE_realization_of_isFreeAction

#check TopComb.Z2.ind_realization_le_of_isFreeAction
/-- info: 'TopComb.Z2.ind_realization_le_of_isFreeAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ind_realization_le_of_isFreeAction

#check TopComb.Z2.indexLE_quotientJoin
/--
info: 'TopComb.Z2.indexLE_quotientJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.indexLE_quotientJoin

#check TopComb.Z2.ind_quotientJoin_succ_le
/--
info: 'TopComb.Z2.ind_quotientJoin_succ_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ind_quotientJoin_succ_le
