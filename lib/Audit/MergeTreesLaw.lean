module

import TopComb.MergeTrees.LeftInversion
import TopComb.MergeTrees.RealizationLaw
import TopComb.MergeTrees.PartitionChains
import TopComb.MergeTrees.LevelPartitions
import TopComb.MergeTrees.MaxChains

/-!
# Axiom audit: the law of the tree realization number and maximal chains of partitions

`MergeTrees/LeftInversion.lean`, `MergeTrees/RealizationLaw.lean`,
`MergeTrees/PartitionChains.lean`, `MergeTrees/LevelPartitions.lean` and
`MergeTrees/MaxChains.lean` (arXiv:2107.11212, Theorem 3.19, Theorem 4.1, Corollary 4.2,
Propositions 4.4, 4.5, 4.8, Corollary 4.6). Definitions are guarded with `#check`; every guarded
axiom list is `[propext, Classical.choice, Quot.sound]` or a subset.
-/
#check @TopComb.MergeTrees.leftInv

#check @TopComb.MergeTrees.permRealization

#check @TopComb.MergeTrees.insertLast

#check @TopComb.MergeTrees.insertLastEquiv

#check @TopComb.MergeTrees.lehmerEquiv

#check @TopComb.MergeTrees.countFn

#check @TopComb.MergeTrees.realizationCount

#check @TopComb.MergeTrees.uniformLaw

#check @TopComb.MergeTrees.realizationLaw

#check @TopComb.MergeTrees.realizationMultiset

#check @TopComb.MergeTrees.uniformMean

#check @TopComb.MergeTrees.uniformVariance

#check @TopComb.MergeTrees.IsCoverSeq

#check @TopComb.MergeTrees.coverSeqs

#check @TopComb.MergeTrees.finpartitionBoundedOrder

#check @TopComb.MergeTrees.merge

/--
info: 'TopComb.MergeTrees.leftInv_bijOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.leftInv_bijOn

/--
info: 'TopComb.MergeTrees.leftInv_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.leftInv_injective

/--
info: 'TopComb.MergeTrees.lehmerEquiv_apply_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.lehmerEquiv_apply_val

/--
info: 'TopComb.MergeTrees.permRealization_insertLast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.permRealization_insertLast

/--
info: 'TopComb.MergeTrees.leftInv_insertLast_castSucc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.leftInv_insertLast_castSucc

/--
info: 'TopComb.MergeTrees.leftInv_insertLast_last' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.leftInv_insertLast_last

/--
info: 'TopComb.MergeTrees.leftInv_swap_zero_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.leftInv_swap_zero_two

/--
info: 'TopComb.MergeTrees.countFn_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.countFn_mul

/--
info: 'TopComb.MergeTrees.realizationCount_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.realizationCount_succ

/--
info: 'TopComb.MergeTrees.realizationLaw_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.realizationLaw_succ

/--
info: 'TopComb.MergeTrees.realizationLaw_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.realizationLaw_one

/--
info: 'TopComb.MergeTrees.realizationLaw_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.realizationLaw_eq_mul

/--
info: 'TopComb.MergeTrees.realizationLaw_eq_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.realizationLaw_eq_prod

/--
info: 'TopComb.MergeTrees.count_realizationMultiset_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.count_realizationMultiset_succ

/--
info: 'TopComb.MergeTrees.realizationMultiset_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.realizationMultiset_succ

/--
info: 'TopComb.MergeTrees.realizationMultiset_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.realizationMultiset_one

/--
info: 'TopComb.MergeTrees.realizationMultiset_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.realizationMultiset_four

/--
info: 'TopComb.MergeTrees.sum_permRealization_pow_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.sum_permRealization_pow_succ

/--
info: 'TopComb.MergeTrees.sum_permRealization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.sum_permRealization

/--
info: 'TopComb.MergeTrees.sum_mul_realizationLaw' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.sum_mul_realizationLaw

/--
info: 'TopComb.MergeTrees.uniformMean_permRealization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.uniformMean_permRealization

/--
info: 'TopComb.MergeTrees.uniformMean_permRealization_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.uniformMean_permRealization_sq

/--
info: 'TopComb.MergeTrees.uniformVariance_permRealization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.uniformVariance_permRealization

/--
info: 'TopComb.MergeTrees.uniformMean_log_permRealization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.uniformMean_log_permRealization

/--
info: 'TopComb.MergeTrees.Flag.exists_isCoverSeq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.Flag.exists_isCoverSeq

/--
info: 'TopComb.MergeTrees.card_flag_eq_card_coverSeqs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.card_flag_eq_card_coverSeqs

/--
info: 'TopComb.MergeTrees.card_coverSeqs_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.card_coverSeqs_succ

/--
info: 'TopComb.MergeTrees.covBy_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.covBy_iff

/--
info: 'TopComb.MergeTrees.card_covBy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.card_covBy

/--
info: 'TopComb.MergeTrees.eq_top_iff_card_parts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.eq_top_iff_card_parts

/--
info: 'TopComb.MergeTrees.card_coverSeqs_finpartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.card_coverSeqs_finpartition

/--
info: 'TopComb.MergeTrees.card_flag_finpartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.card_flag_finpartition

/--
info: 'TopComb.MergeTrees.card_flag_finpartition_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.card_flag_finpartition_four

#check @TopComb.MergeTrees.coverSeqEquivFlag

#check @TopComb.MergeTrees.HTree.leafSet

#check @TopComb.MergeTrees.HTree.blocksAt

#check @TopComb.MergeTrees.HTree.IsStandard

#check @TopComb.MergeTrees.HTree.chain

#check @TopComb.MergeTrees.StandardMergeTree

#check @TopComb.MergeTrees.StandardMergeTree.chainEquiv

#check @TopComb.MergeTrees.treeOf

#check @TopComb.MergeTrees.standardMergeTreeEquivFlag

/--
info: 'TopComb.MergeTrees.isCoverSeq_length' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.isCoverSeq_length

/--
info: 'TopComb.MergeTrees.HTree.card_blocksAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.HTree.card_blocksAt

/--
info: 'TopComb.MergeTrees.HTree.iso_of_blocksAt_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.HTree.iso_of_blocksAt_eq

/--
info: 'TopComb.MergeTrees.HTree.Iso.blocksAt_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.HTree.Iso.blocksAt_eq

/--
info: 'TopComb.MergeTrees.HTree.isCoverSeq_chain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.HTree.isCoverSeq_chain

/--
info: 'TopComb.MergeTrees.HTree.iso_of_chain_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.HTree.iso_of_chain_eq

/--
info: 'TopComb.MergeTrees.isStandard_treeOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.isStandard_treeOf

/--
info: 'TopComb.MergeTrees.chain_treeOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.chain_treeOf

/--
info: 'TopComb.MergeTrees.StandardMergeTree.isGeneric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.StandardMergeTree.isGeneric

/--
info: 'TopComb.MergeTrees.flag_standardMergeTreeEquivFlag' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.flag_standardMergeTreeEquivFlag

/--
info: 'TopComb.MergeTrees.card_standardMergeTree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.card_standardMergeTree

#check @TopComb.MergeTrees.combClasses

#check @TopComb.MergeTrees.HTree.toStandard

#check @TopComb.MergeTrees.standardEquivCombClasses

#check @TopComb.MergeTrees.combClassesEquivFlag

/--
info: 'TopComb.MergeTrees.map_rankIn_eq_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.map_rankIn_eq_range

/--
info: 'TopComb.MergeTrees.HTree.isStandard_toStandard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.HTree.isStandard_toStandard

/--
info: 'TopComb.MergeTrees.StandardMergeTree.toCombClass_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.StandardMergeTree.toCombClass_injective

/--
info: 'TopComb.MergeTrees.StandardMergeTree.toCombClass_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.StandardMergeTree.toCombClass_surjective

/--
info: 'TopComb.MergeTrees.card_combClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.card_combClasses

/--
info: 'TopComb.MergeTrees.card_combClasses_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MergeTrees.card_combClasses_eq_sum
