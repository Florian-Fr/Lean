import TopComb.Probability.LocalLemma
import TopComb.TolerantTverberg.AffineCenters
import TopComb.TolerantTverberg.ColorDeletion
import TopComb.TolerantTverberg.Dimension.Lemmas
import TopComb.TolerantTverberg.PlanarExample

/-! # Axiom audit: Tverberg partitions with tolerance

Results of M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, and the Lovász local lemma.
-/

#check @TopComb.LocalLemma.prod_one_sub_le_measureReal
/--
info: 'TopComb.LocalLemma.prod_one_sub_le_measureReal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalLemma.prod_one_sub_le_measureReal

#check @TopComb.LocalLemma.exists_forall_notMem
/--
info: 'TopComb.LocalLemma.exists_forall_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalLemma.exists_forall_notMem

#check @TopComb.LocalLemma.exists_forall_notMem_of_iIndepFun
/--
info: 'TopComb.LocalLemma.exists_forall_notMem_of_iIndepFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalLemma.exists_forall_notMem_of_iIndepFun

#check @TopComb.LocalLemma.exists_forall_not_of_card_le
/--
info: 'TopComb.LocalLemma.exists_forall_not_of_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalLemma.exists_forall_not_of_card_le

#check @TopComb.LocalLemma.exists_forall_not_of_sum_le
/--
info: 'TopComb.LocalLemma.exists_forall_not_of_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalLemma.exists_forall_not_of_sum_le

#check @TopComb.LocalLemma.exists_forall_not_of_card_mul_le
/--
info: 'TopComb.LocalLemma.exists_forall_not_of_card_mul_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalLemma.exists_forall_not_of_card_mul_le

#check @TopComb.TolerantTverberg.simplex
/--
info: 'TopComb.TolerantTverberg.simplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.simplex

#check @TopComb.TolerantTverberg.face
/--
info: 'TopComb.TolerantTverberg.face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.face

#check @TopComb.TolerantTverberg.IsTolerant
/--
info: 'TopComb.TolerantTverberg.IsTolerant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.IsTolerant

#check @TopComb.TolerantTverberg.IsTolerant.mul_le_card
/--
info: 'TopComb.TolerantTverberg.IsTolerant.mul_le_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.IsTolerant.mul_le_card

#check @TopComb.TolerantTverberg.IsTolerant.merge
/--
info: 'TopComb.TolerantTverberg.IsTolerant.merge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.IsTolerant.merge

#check @TopComb.TolerantTverberg.Guarantees
/--
info: 'TopComb.TolerantTverberg.Guarantees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.Guarantees

#check @TopComb.TolerantTverberg.topNumber
/--
info: 'TopComb.TolerantTverberg.topNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.topNumber

#check @TopComb.TolerantTverberg.exists_guarantees
/--
info: 'TopComb.TolerantTverberg.exists_guarantees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_guarantees

#check @TopComb.TolerantTverberg.guarantees_topNumber
/--
info: 'TopComb.TolerantTverberg.guarantees_topNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.guarantees_topNumber

#check @TopComb.TolerantTverberg.topNumber_le_iff
/--
info: 'TopComb.TolerantTverberg.topNumber_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.topNumber_le_iff

#check @TopComb.TolerantTverberg.guarantees_card_iff
/--
info: 'TopComb.TolerantTverberg.guarantees_card_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.guarantees_card_iff

#check @TopComb.TolerantTverberg.mul_le_topNumber
/--
info: 'TopComb.TolerantTverberg.mul_le_topNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.mul_le_topNumber

#check @TopComb.TolerantTverberg.topNumber_le_block
/--
info: 'TopComb.TolerantTverberg.topNumber_le_block' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.topNumber_le_block

#check @TopComb.TolerantTverberg.topNumber_le_of_isPrimePow
/--
info: 'TopComb.TolerantTverberg.topNumber_le_of_isPrimePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.topNumber_le_of_isPrimePow

#check @TopComb.TolerantTverberg.topNumber_one_le
/--
info: 'TopComb.TolerantTverberg.topNumber_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.topNumber_one_le

#check @TopComb.TolerantTverberg.exists_isTolerant_of_isPrimePow
/--
info: 'TopComb.TolerantTverberg.exists_isTolerant_of_isPrimePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_isTolerant_of_isPrimePow

#check @TopComb.TolerantTverberg.exists_perm_colorPoint_eq_of_isPrimePow
/--
info: 'TopComb.TolerantTverberg.exists_perm_colorPoint_eq_of_isPrimePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_perm_colorPoint_eq_of_isPrimePow

#check @TopComb.TolerantTverberg.exists_rainbow_equal_coefficients_of_isPrimePow
/--
info: 'TopComb.TolerantTverberg.exists_rainbow_equal_coefficients_of_isPrimePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_rainbow_equal_coefficients_of_isPrimePow

#check @TopComb.TolerantTverberg.not_equivariant_join
/--
info: 'TopComb.TolerantTverberg.not_equivariant_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.not_equivariant_join

#check @TopComb.TolerantTverberg.exists_facet_meets_diagonal
/--
info: 'TopComb.TolerantTverberg.exists_facet_meets_diagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_facet_meets_diagonal

#check @TopComb.TolerantTverberg.exists_forall_sub_sqrt_le_card_agreements
/--
info: 'TopComb.TolerantTverberg.exists_forall_sub_sqrt_le_card_agreements' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_forall_sub_sqrt_le_card_agreements

#check @TopComb.TolerantTverberg.exists_isAvoidanceNet
/--
info: 'TopComb.TolerantTverberg.exists_isAvoidanceNet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_isAvoidanceNet

#check @TopComb.TolerantTverberg.exists_isAvoidanceNet_fin
/--
info: 'TopComb.TolerantTverberg.exists_isAvoidanceNet_fin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_isAvoidanceNet_fin

#check @TopComb.TolerantTverberg.netBound_eq_sum_logb
/--
info: 'TopComb.TolerantTverberg.netBound_eq_sum_logb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.netBound_eq_sum_logb

#check @TopComb.TolerantTverberg.log_two_mul_netBound_le
/--
info: 'TopComb.TolerantTverberg.log_two_mul_netBound_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.log_two_mul_netBound_le

#check @TopComb.TolerantTverberg.exists_forall_nonempty_iInter_of_extends
/--
info: 'TopComb.TolerantTverberg.exists_forall_nonempty_iInter_of_extends' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_forall_nonempty_iInter_of_extends

#check @TopComb.TolerantTverberg.exists_isAvoidanceNet_badLabelings
/--
info: 'TopComb.TolerantTverberg.exists_isAvoidanceNet_badLabelings' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_isAvoidanceNet_badLabelings

#check @TopComb.TolerantTverberg.exists_forall_isTolerant_of_lt
/--
info: 'TopComb.TolerantTverberg.exists_forall_isTolerant_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_forall_isTolerant_of_lt

#check @TopComb.TolerantTverberg.guarantees_of_lt
/--
info: 'TopComb.TolerantTverberg.guarantees_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.guarantees_of_lt

#check @TopComb.TolerantTverberg.topNumber_le_mul_add_sqrt_mul_log
/--
info: 'TopComb.TolerantTverberg.topNumber_le_mul_add_sqrt_mul_log' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.topNumber_le_mul_add_sqrt_mul_log

#check @TopComb.TolerantTverberg.topNumber_le_ceil_half
/--
info: 'TopComb.TolerantTverberg.topNumber_le_ceil_half' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.topNumber_le_ceil_half

#check @TopComb.TolerantTverberg.fixProb
/--
info: 'TopComb.TolerantTverberg.fixProb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.fixProb

#check @TopComb.TolerantTverberg.fixProb_eq
/--
info: 'TopComb.TolerantTverberg.fixProb_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.fixProb_eq

#check @TopComb.TolerantTverberg.exists_perm_colorPoint_eq_of_lt
/--
info: 'TopComb.TolerantTverberg.exists_perm_colorPoint_eq_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_perm_colorPoint_eq_of_lt

#check @TopComb.TolerantTverberg.exists_rainbow_equal_coefficients_of_lt
/--
info: 'TopComb.TolerantTverberg.exists_rainbow_equal_coefficients_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_rainbow_equal_coefficients_of_lt

#check @TopComb.TolerantTverberg.exists_forall_exists_perm_colorPoint_eq
/--
info: 'TopComb.TolerantTverberg.exists_forall_exists_perm_colorPoint_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_forall_exists_perm_colorPoint_eq

#check @TopComb.TolerantTverberg.exists_perm_forall_class_deletion_of_lt
/--
info: 'TopComb.TolerantTverberg.exists_perm_forall_class_deletion_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_perm_forall_class_deletion_of_lt

#check @TopComb.TolerantTverberg.exists_rainbow_forall_class_deletion_of_lt
/--
info: 'TopComb.TolerantTverberg.exists_rainbow_forall_class_deletion_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_rainbow_forall_class_deletion_of_lt

#check @TopComb.TolerantTverberg.exists_forall_exists_perm_class_deletion
/--
info: 'TopComb.TolerantTverberg.exists_forall_exists_perm_class_deletion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_forall_exists_perm_class_deletion

#check @TopComb.TolerantTverberg.exists_perm_isTolerant_of_lt
/--
info: 'TopComb.TolerantTverberg.exists_perm_isTolerant_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_perm_isTolerant_of_lt

#check @TopComb.TolerantTverberg.exists_rainbow_isTolerant_of_lt
/--
info: 'TopComb.TolerantTverberg.exists_rainbow_isTolerant_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_rainbow_isTolerant_of_lt

#check @TopComb.TolerantTverberg.exists_forall_exists_perm_isTolerant
/--
info: 'TopComb.TolerantTverberg.exists_forall_exists_perm_isTolerant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_forall_exists_perm_isTolerant

#check @TopComb.TolerantTverberg.exists_forall_exists_perm_isTolerant_vertices
/--
info: 'TopComb.TolerantTverberg.exists_forall_exists_perm_isTolerant_vertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_forall_exists_perm_isTolerant_vertices

#check @TopComb.TolerantTverberg.add_one_le_card_colors
/--
info: 'TopComb.TolerantTverberg.add_one_le_card_colors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.add_one_le_card_colors

#check @TopComb.TolerantTverberg.Blocks
/--
info: 'TopComb.TolerantTverberg.Blocks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.Blocks

#check @TopComb.TolerantTverberg.IsUniversalCenter
/--
info: 'TopComb.TolerantTverberg.IsUniversalCenter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.IsUniversalCenter

#check @TopComb.TolerantTverberg.IsTverbergCenter
/--
info: 'TopComb.TolerantTverberg.IsTverbergCenter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.IsTverbergCenter

#check @TopComb.TolerantTverberg.CenterConjectureAt
/--
info: 'TopComb.TolerantTverberg.CenterConjectureAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.CenterConjectureAt

#check @TopComb.TolerantTverberg.CenterConjecture
/--
info: 'TopComb.TolerantTverberg.CenterConjecture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.CenterConjecture

#check @TopComb.TolerantTverberg.isUniversalCenter_iff_exists_isTverbergCenter
/--
info: 'TopComb.TolerantTverberg.isUniversalCenter_iff_exists_isTverbergCenter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.isUniversalCenter_iff_exists_isTverbergCenter

#check @TopComb.TolerantTverberg.exists_isUniversalCenter_iff_exists_disjoint
/--
info: 'TopComb.TolerantTverberg.exists_isUniversalCenter_iff_exists_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_isUniversalCenter_iff_exists_disjoint

#check @TopComb.TolerantTverberg.exists_isUniversalCenter_of_affine
/--
info: 'TopComb.TolerantTverberg.exists_isUniversalCenter_of_affine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_isUniversalCenter_of_affine

#check @TopComb.TolerantTverberg.exists_isUniversalCenter_real
/--
info: 'TopComb.TolerantTverberg.exists_isUniversalCenter_real' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_isUniversalCenter_real

#check @TopComb.TolerantTverberg.centerConjectureAt_one
/--
info: 'TopComb.TolerantTverberg.centerConjectureAt_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.centerConjectureAt_one

#check @TopComb.TolerantTverberg.exists_planar_not_isUniversalCenter
/--
info: 'TopComb.TolerantTverberg.exists_planar_not_isUniversalCenter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_planar_not_isUniversalCenter

#check @TopComb.TolerantTverberg.not_centerConjectureAt
/--
info: 'TopComb.TolerantTverberg.not_centerConjectureAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.not_centerConjectureAt

#check @TopComb.TolerantTverberg.not_centerConjecture
/--
info: 'TopComb.TolerantTverberg.not_centerConjecture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.not_centerConjecture

#check @TopComb.TolerantTverberg.exists_not_isUniversalCenter_of_pow_eight_le
/--
info: 'TopComb.TolerantTverberg.exists_not_isUniversalCenter_of_pow_eight_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_not_isUniversalCenter_of_pow_eight_le

#check @TopComb.TolerantTverberg.exists_forall_not_centerConjectureAt_mul
/--
info: 'TopComb.TolerantTverberg.exists_forall_not_centerConjectureAt_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.exists_forall_not_centerConjectureAt_mul

#check @TopComb.TolerantTverberg.infinite_setOf_forall_not_centerConjectureAt
/--
info: 'TopComb.TolerantTverberg.infinite_setOf_forall_not_centerConjectureAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.infinite_setOf_forall_not_centerConjectureAt

#check @TopComb.TolerantTverberg.infinite_setOf_not_centerConjectureAt
/--
info: 'TopComb.TolerantTverberg.infinite_setOf_not_centerConjectureAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.infinite_setOf_not_centerConjectureAt

#check @TopComb.TolerantTverberg.Dimension.IsHalfSpaceMap.isTuple_of_nonempty_interPts
/--
info: 'TopComb.TolerantTverberg.Dimension.IsHalfSpaceMap.isTuple_of_nonempty_interPts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.Dimension.IsHalfSpaceMap.isTuple_of_nonempty_interPts

#check @TopComb.TolerantTverberg.Dimension.IsConeData.abs_interNum_le
/--
info: 'TopComb.TolerantTverberg.Dimension.IsConeData.abs_interNum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.Dimension.IsConeData.abs_interNum_le

#check @TopComb.TolerantTverberg.Dimension.exists_isHalfSpaceMap_interNum_eq_add
/--
info: 'TopComb.TolerantTverberg.Dimension.exists_isHalfSpaceMap_interNum_eq_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.Dimension.exists_isHalfSpaceMap_interNum_eq_add

#check @TopComb.TolerantTverberg.Dimension.sum_extend_eq
/--
info: 'TopComb.TolerantTverberg.Dimension.sum_extend_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.Dimension.sum_extend_eq

#check @TopComb.TolerantTverberg.Dimension.exp_le_choose
/--
info: 'TopComb.TolerantTverberg.Dimension.exp_le_choose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.Dimension.exp_le_choose

#check @TopComb.TolerantTverberg.Dimension.signsStmt_pow_eight
/--
info: 'TopComb.TolerantTverberg.Dimension.signsStmt_pow_eight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.Dimension.signsStmt_pow_eight

#check @TopComb.TolerantTverberg.Dimension.exists_forall_exists_interNum_eq_zero
/--
info: 'TopComb.TolerantTverberg.Dimension.exists_forall_exists_interNum_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.Dimension.exists_forall_exists_interNum_eq_zero

#check @TopComb.TolerantTverberg.Dimension.Region.exists_disjunction
/--
info: 'TopComb.TolerantTverberg.Dimension.Region.exists_disjunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.Dimension.Region.exists_disjunction

#check @TopComb.TolerantTverberg.Dimension.exists_isPLOn_isHalfSpaceMap_eqOn
/--
info: 'TopComb.TolerantTverberg.Dimension.exists_isPLOn_isHalfSpaceMap_eqOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.Dimension.exists_isPLOn_isHalfSpaceMap_eqOn

#check @TopComb.TolerantTverberg.Dimension.exists_isHalfSpaceMap_iInter_eq_empty
/--
info: 'TopComb.TolerantTverberg.Dimension.exists_isHalfSpaceMap_iInter_eq_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TolerantTverberg.Dimension.exists_isHalfSpaceMap_iInter_eq_empty
