import TopComb.Morse.PartitionLatticeCohomology
import TopComb.Morse.PartitionLatticeHomology
import TopComb.Morse.PartitionLatticeMoebius

/-!
# Axiom audit: the partition lattice

The statements of the results on the partition lattice and its order complex, and a check that they
depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

#check @TopComb.blockSetoid
/--
info: 'TopComb.blockSetoid' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockSetoid

#check @TopComb.splitSetoid
/--
info: 'TopComb.splitSetoid' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splitSetoid

#check @TopComb.mergeBlocks
/--
info: 'TopComb.mergeBlocks' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mergeBlocks

#check @TopComb.covBy_iff_exists_mergeBlocks
/--
info: 'TopComb.covBy_iff_exists_mergeBlocks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.covBy_iff_exists_mergeBlocks

#check @TopComb.isAtom_iff_exists_blockSetoid
/--
info: 'TopComb.isAtom_iff_exists_blockSetoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAtom_iff_exists_blockSetoid

#check @TopComb.partitionRank_add_numBlocks
/--
info: 'TopComb.partitionRank_add_numBlocks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionRank_add_numBlocks

#check @TopComb.numBlocks_mergeBlocks
/--
info: 'TopComb.numBlocks_mergeBlocks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.numBlocks_mergeBlocks

#check @TopComb.covBy_iff_partitionRank
/--
info: 'TopComb.covBy_iff_partitionRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.covBy_iff_partitionRank

#check @TopComb.partitionGradeOrder
/--
info: 'TopComb.partitionGradeOrder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionGradeOrder

#check @TopComb.finpartitionOrderIso
/--
info: 'TopComb.finpartitionOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finpartitionOrderIso

#check @TopComb.setoidCongr
/--
info: 'TopComb.setoidCongr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.setoidCongr

#check @TopComb.properPartitionCongr
/--
info: 'TopComb.properPartitionCongr' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.properPartitionCongr

#check @TopComb.setoidMulAction
/--
info: 'TopComb.setoidMulAction' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.setoidMulAction

#check @TopComb.properPartitionMulAction
/--
info: 'TopComb.properPartitionMulAction' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.properPartitionMulAction

#check @TopComb.iciSetoidOrderIso
/--
info: 'TopComb.iciSetoidOrderIso' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iciSetoidOrderIso

#check @TopComb.nonempty_iciAtomOrderIso
/--
info: 'TopComb.nonempty_iciAtomOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_iciAtomOrderIso

#check @TopComb.ioiSetoidOrderIso
/--
info: 'TopComb.ioiSetoidOrderIso' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ioiSetoidOrderIso

#check @TopComb.nonempty_properPartition_iff
/--
info: 'TopComb.nonempty_properPartition_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_properPartition_iff

#check @TopComb.isEmpty_properPartition_iff
/--
info: 'TopComb.isEmpty_properPartition_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmpty_properPartition_iff

#check @TopComb.wordSetoid
/--
info: 'TopComb.wordSetoid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wordSetoid

#check @TopComb.wordSetoid_le_iff
/--
info: 'TopComb.wordSetoid_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wordSetoid_le_iff

#check @TopComb.wordSetoid_Iio
/--
info: 'TopComb.wordSetoid_Iio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wordSetoid_Iio

#check @TopComb.partitionStem
/--
info: 'TopComb.partitionStem' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionStem

#check @TopComb.partitionPivot
/--
info: 'TopComb.partitionPivot' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionPivot

#check @TopComb.partitionPivot_ne
/--
info: 'TopComb.partitionPivot_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionPivot_ne

#check @TopComb.partitionPivot_comparable
/--
info: 'TopComb.partitionPivot_comparable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionPivot_comparable

#check @TopComb.partitionChainMatching
/--
info: 'TopComb.partitionChainMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionChainMatching

#check @TopComb.isAcyclic_partitionChainMatching
/--
info: 'TopComb.isAcyclic_partitionChainMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAcyclic_partitionChainMatching

#check @TopComb.flagChain
/--
info: 'TopComb.flagChain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flagChain

#check @TopComb.flagChain_injective
/--
info: 'TopComb.flagChain_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flagChain_injective

#check @TopComb.mem_critical_partitionChainMatching
/--
info: 'TopComb.mem_critical_partitionChainMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_critical_partitionChainMatching

#check @TopComb.natCard_pointedWords
/--
info: 'TopComb.natCard_pointedWords' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natCard_pointedWords

#check @TopComb.permWordEquiv
/--
info: 'TopComb.permWordEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.permWordEquiv

#check @TopComb.card_le_of_isChain_properPartition
/--
info: 'TopComb.card_le_of_isChain_properPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_of_isChain_properPartition

#check @TopComb.nonempty_homotopyEquiv_sphereBouquet_properPartition
/--
info: 'TopComb.nonempty_homotopyEquiv_sphereBouquet_properPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphereBouquet_properPartition

#check @TopComb.isEmpty_realization_properPartition
/--
info: 'TopComb.isEmpty_realization_properPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmpty_realization_properPartition

#check @TopComb.eulerChar_orderComplex_properPartition
/--
info: 'TopComb.eulerChar_orderComplex_properPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_orderComplex_properPartition

#check @TopComb.natCard_properPartition_of_card_eq_three
/--
info: 'TopComb.natCard_properPartition_of_card_eq_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natCard_properPartition_of_card_eq_three

#check @TopComb.mu_bot_top_setoid
/--
info: 'TopComb.mu_bot_top_setoid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mu_bot_top_setoid

#check @TopComb.IsWedgeMatching
/--
info: 'TopComb.IsWedgeMatching' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWedgeMatching

#check @TopComb.IsWedgeMatching.criticalCohomologyEquiv
/--
info: 'TopComb.IsWedgeMatching.criticalCohomologyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWedgeMatching.criticalCohomologyEquiv

#check @TopComb.IsWedgeMatching.criticalCohomologyBasis
/--
info: 'TopComb.IsWedgeMatching.criticalCohomologyBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWedgeMatching.criticalCohomologyBasis

#check @TopComb.IsWedgeMatching.criticalCohomologyBasis_apply
/--
info: 'TopComb.IsWedgeMatching.criticalCohomologyBasis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWedgeMatching.criticalCohomologyBasis_apply

#check @TopComb.IsWedgeMatching.finrank_reducedCellCohomology
/--
info: 'TopComb.IsWedgeMatching.finrank_reducedCellCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWedgeMatching.finrank_reducedCellCohomology

#check @TopComb.IsWedgeMatching.free_cohomology
/--
info: 'TopComb.IsWedgeMatching.free_cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWedgeMatching.free_cohomology

#check @TopComb.nerveNOrderIsoFace
/--
info: 'TopComb.nerveNOrderIsoFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveNOrderIsoFace

#check @TopComb.isWedgeMatching_nerve
/--
info: 'TopComb.isWedgeMatching_nerve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isWedgeMatching_nerve

#check @TopComb.flagSimplex
/--
info: 'TopComb.flagSimplex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flagSimplex

#check @TopComb.partitionCohomologyBasis
/--
info: 'TopComb.partitionCohomologyBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionCohomologyBasis

#check @TopComb.partitionCohomologyBasis_apply
/--
info: 'TopComb.partitionCohomologyBasis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionCohomologyBasis_apply

#check @TopComb.finrank_reducedCellCohomology_properPartition
/--
info: 'TopComb.finrank_reducedCellCohomology_properPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_reducedCellCohomology_properPartition

#check @TopComb.subsingleton_reducedCellCohomology_properPartition
/--
info: 'TopComb.subsingleton_reducedCellCohomology_properPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_reducedCellCohomology_properPartition

#check @TopComb.nerveCohomologyOrderComplexEquiv
/--
info: 'TopComb.nerveCohomologyOrderComplexEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveCohomologyOrderComplexEquiv

#check @TopComb.partitionSingularCohomologyBasis
/--
info: 'TopComb.partitionSingularCohomologyBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionSingularCohomologyBasis

#check @TopComb.partitionSingularCohomologyBasis_apply
/--
info: 'TopComb.partitionSingularCohomologyBasis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionSingularCohomologyBasis_apply

#check @TopComb.wordCycle
/--
info: 'TopComb.wordCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wordCycle

#check @TopComb.bd_wordCycle
/--
info: 'TopComb.bd_wordCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bd_wordCycle

#check @TopComb.wordCycle_apply_flagVertices
/--
info: 'TopComb.wordCycle_apply_flagVertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wordCycle_apply_flagVertices

#check @TopComb.eq_zero_of_apply_flagVertices
/--
info: 'TopComb.eq_zero_of_apply_flagVertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_apply_flagVertices

#check @TopComb.partitionHomologyBasis
/--
info: 'TopComb.partitionHomologyBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionHomologyBasis

#check @TopComb.partitionHomologyBasis_apply
/--
info: 'TopComb.partitionHomologyBasis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionHomologyBasis_apply

#check @TopComb.pairing_partitionHomologyBasis
/--
info: 'TopComb.pairing_partitionHomologyBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairing_partitionHomologyBasis

#check @TopComb.finrank_redHom_properPartition
/--
info: 'TopComb.finrank_redHom_properPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_redHom_properPartition

#check @TopComb.partitionSingularHomologyBasis
/--
info: 'TopComb.partitionSingularHomologyBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionSingularHomologyBasis

#check @TopComb.partitionSingularHomologyBasis_apply
/--
info: 'TopComb.partitionSingularHomologyBasis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionSingularHomologyBasis_apply
