# From Trees to Barcodes and back again II: Combinatorial and probabilistic aspects of a topological inverse problem

Justin Curry, Jordan DeSha, Adélie Garin, Kathryn Hess, Lida Kanari, Brendan Mallery, *From Trees to
Barcodes and back again II: Combinatorial and probabilistic aspects of a topological inverse
problem*, arXiv (2021).

Source: arXiv:2107.11212 — https://arxiv.org/abs/2107.11212

Formalized in this collection; the authors of the paper were not involved.

A merge tree is a rooted binary tree with heights that increase towards the root, and the Elder rule
assigns to it a barcode, one bar for each leaf. The tree realization number R(B) of a strict barcode
B is the number of merge trees with barcode B; it is the product of the indices of the bars and
depends only on the permutation that maps birth order to death order, as the product of the entries
of its left inversion vector. The paper shows that the combinatorial classes of merge trees with n +
1 leaves correspond to the maximal chains of the lattice of partitions of {0, …, n}, so that there
are (n + 1)! n!/2^n of them, and determines the law of R under the uniform distribution on the
symmetric group: a Dirichlet convolution of uniform laws, with explicit mean, second moment,
variance and mean logarithm. Proposition 2.20 (quoted from Curry and from arXiv:2010.11620), Lemmas
2.27, 3.4, 3.5, 3.6, 3.12 and 3.17, Theorems 3.19 and 4.1, Corollaries 4.2 and 4.6, Propositions
4.4, 4.5 and 4.8, Examples 2.19, 3.2, 3.22 and 4.3, Remark 4.7, and the agreement of Definition 2.6
with Remark 2.7. Lemma 3.12 is formalized for the left weak order. Merge trees are binary trees with
real heights up to exchanging the two children of a node, and their barcodes are given by the Elder
rule.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Proposition 2.20 | `TopComb.MergeTrees.realizationNumber_eq_prod_index` | proved | The number of merge trees up to isomorphism whose Elder-rule barcode is a given strict barcode is the product of the indices of its finite bars. |
| Proposition 2.20, induction step | `TopComb.MergeTrees.realizationNumber_succ` | proved | Adding a bar with the largest birth multiplies the number of realizing merge trees by the index of the new bar. |
| Proposition 2.20, existence | `TopComb.MergeTrees.realizationNumber_pos` | proved | Every strict barcode is the barcode of a merge tree. |
| Example 2.17, number of bars | `TopComb.MergeTrees.HTree.card_barcode` | proved | The Elder-rule barcode of a merge tree has one bar for each leaf. |
| Example 2.17, births | `TopComb.MergeTrees.HTree.fst_mem_leaves_of_mem_barcode` | proved | Every bar of the Elder-rule barcode is born at a leaf. |
| Example 2.17, deaths | `TopComb.MergeTrees.HTree.snd_mem_nodes_of_mem_finiteBars` | proved | Every finite bar of the Elder-rule barcode dies at an internal node. |
| Definition 2.2, isomorphism | `TopComb.MergeTrees.HTree.Iso.barcode_eq` | proved | Isomorphic merge trees have the same barcode. |
| Example 2.19 | `TopComb.MergeTrees.MergeTree.exists_strictBarcode_of_isGeneric` | proved | The barcode of a generic merge tree is strict. |
| Definition 2.6 and Remark 2.7 | `TopComb.MergeTrees.HTree.combEquivDef_iff` | proved | For trees with distinct leaf heights, an isomorphism that preserves the order of the leaves and the order of the internal nodes exists if and only if the two trees agree after all heights are replaced by their ranks among the leaves and among the internal nodes. |
| Definition 2.6, merge trees | `TopComb.MergeTrees.MergeTree.combEquiv_mk_iff` | proved | For merge trees with distinct leaf heights, equality of the combinatorial classes is the combinatorial equivalence of Definition 2.6. |
| Definition 2.24 | `TopComb.MergeTrees.StrictBarcode.combEquiv_iff` | proved | Two strict barcodes have the same permutation type if and only if their deaths are in the same order. |
| Lemma 2.27 | `TopComb.MergeTrees.combEquiv_of_combType_eq` | proved | Combinatorially equivalent merge trees have barcodes of the same permutation type. |
| Lemma 3.4 | `TopComb.MergeTrees.realizationNumber_eq_permRealization` | proved | The realization number of a strict barcode is the product of the entries of the left inversion vector of its permutation type. |
| Lemma 3.4, barcode form | `TopComb.MergeTrees.realizationNumber_eq_prod_leftInvVector` | proved | The realization number of a strict barcode is the product of the entries of its left inversion vector. |
| Lemma 3.4, entries | `TopComb.MergeTrees.StrictBarcode.index_succ_eq_leftInv` | proved | The index of the i-th finite bar is the i-th entry of the left inversion vector of the permutation type. |
| Definition 3.1 | `TopComb.MergeTrees.StrictBarcode.leftInvVector_eq_index` | proved | The i-th entry of the left inversion vector of a strict barcode is the index of the i-th finite bar. |
| Remark after Lemma 3.4 | `TopComb.MergeTrees.realizationNumber_eq_of_combEquiv` | proved | Combinatorially equivalent strict barcodes have the same realization number. |
| Example 3.2 | `TopComb.MergeTrees.leftInvVector_example32` | proved | The barcode {[0, ∞), [1, 7), [2, 6), [3, 5), [4, 8)} has left inversion vector (1, 2, 3, 1) and realization number 6. |
| Example 3.2, permutation | `TopComb.MergeTrees.leftInv_swap_zero_two` | proved | The permutation [3 2 1 4] has left inversion vector (1, 2, 3, 1). |
| Section 3.1, left inversion vectors | `TopComb.MergeTrees.leftInv_bijOn` | proved | The left inversion vector is a bijection from S_n onto [1] × [2] × ⋯ × [n]. |
| Lemma 3.5 (1) | `TopComb.MergeTrees.StrictBarcode.permType_smul` | proved | Multiplying a strict barcode by a positive number gives a strict barcode of the same permutation type. |
| Lemma 3.5 (2) | `TopComb.MergeTrees.StrictBarcode.birth_add_strictMono` | proved | The sum of two strict barcodes has distinct births. |
| Lemma 3.6 | `TopComb.MergeTrees.StrictBarcode.permType_convexComb` | proved | Every convex combination of two strict barcodes of the same permutation type is a strict barcode of this type. |
| Definition 3.9 | `TopComb.MergeTrees.StrictBarcode.permType_standard` | proved | The barcode in standard form of a permutation has this permutation as its permutation type. |
| Definition 3.9, realization number | `TopComb.MergeTrees.realizationNumber_standard` | proved | The realization number of the barcode in standard form of σ is the product of the entries of the left inversion vector of σ. |
| Lemma 3.12 | `TopComb.MergeTrees.permRealization_lt_of_leftWeakLT` | proved | If σ < σ′ in the left weak order, then R(σ) < R(σ′). |
| Lemma 3.12, one step | `TopComb.MergeTrees.permRealization_swap_mul` | proved | If a comes before a + 1 in σ, then R(τ_a σ) = R(σ)(l_v(σ) + 1)/l_v(σ) for the position v = σ⁻¹(a + 1). |
| Lemma 3.12, length | `TopComb.MergeTrees.inversions_swap_mul` | proved | Exchanging the values a and a + 1 of a permutation, where a comes first, adds one inversion. |
| Definition 3.10 as printed | `TopComb.MergeTrees.exists_inversions_lt_of_permRealization_eq` | proved | In S_4 the permutations [1 4 2 3] and [2 3 4 1] = τ₃τ₁τ₂[1 4 2 3] have 2 and 3 inversions and the same realization number 4. |
| Lemma 3.17 | `TopComb.MergeTrees.card_combClassesOfType` | proved | R(σ) is the number of combinatorial classes of merge trees whose barcode is strict of permutation type σ. |
| Theorem 3.19 | `TopComb.MergeTrees.card_combClasses` | proved | There are (n + 1)! n!/2^n combinatorial classes of generic merge trees with n + 1 leaves. |
| Theorem 3.19, sum | `TopComb.MergeTrees.card_combClasses_eq_sum` | proved | The number of combinatorial classes of generic merge trees with n + 1 leaves is the sum of R(σ) over σ ∈ S_n. |
| Theorem 3.19, sum formula | `TopComb.MergeTrees.sum_permRealization` | proved | The sum over σ ∈ S_n of the products of the entries of the left inversion vectors is (n + 1)! n!/2^n. |
| Theorem 3.19, injectivity | `TopComb.MergeTrees.StandardMergeTree.toCombClass_injective` | proved | Non-isomorphic merge trees in standard form lie in different combinatorial classes. |
| Theorem 3.19, representatives | `TopComb.MergeTrees.StandardMergeTree.toCombClass_surjective` | proved | Every combinatorial class of generic merge trees with n + 1 leaves contains a merge tree in standard form. |
| Theorem 3.19, the chain of a tree | `TopComb.MergeTrees.flag_standardMergeTreeEquivFlag` | proved | The bijection with maximal chains sends a merge tree in standard form to its partitions of the leaves into the components at the heights n, n + 1, …, 2n. |
| Theorem 3.19, chains to trees | `TopComb.MergeTrees.chain_treeOf` | proved | The merge tree built from the leaves upwards along a maximal chain has this chain of partitions. |
| Theorem 3.19, standard form | `TopComb.MergeTrees.isStandard_treeOf` | proved | The merge tree built from a maximal chain is in standard form. |
| Theorem 3.19, trees to chains | `TopComb.MergeTrees.HTree.iso_of_chain_eq` | proved | Two merge trees in standard form with the same chain of partitions are isomorphic. |
| Theorem 3.19, number of trees | `TopComb.MergeTrees.card_standardMergeTree` | proved | There are (n + 1)! n!/2^n merge trees in standard form with n + 1 leaves, up to isomorphism. |
| Theorem 3.19, maximal chains | `TopComb.MergeTrees.card_flag_finpartition` | proved | The lattice of partitions of {0, …, n} has ∏_{k=2}^{n+1} binom(k, 2) = (n + 1)! n!/2^n maximal chains. |
| Definition 3.16 | `TopComb.MergeTrees.StandardMergeTree.isGeneric` | proved | Merge trees in standard form are generic. |
| Example 3.22 | `TopComb.MergeTrees.card_flag_finpartition_four` | proved | For n = 3 the lattice of partitions has 18 maximal chains, and (2n − 1)!! = 15. |
| Theorem 4.1 | `TopComb.MergeTrees.realizationLaw_eq_mul` | proved | For k > 1 the law π_k of R under the uniform distribution on S_k is the Dirichlet convolution U_k * π_{k−1}. |
| Theorem 4.1, k = 1 | `TopComb.MergeTrees.realizationLaw_one` | proved | The law π_1 is the uniform distribution U_1. |
| Theorem 4.1, consequence | `TopComb.MergeTrees.realizationLaw_eq_prod` | proved | π_n = U_n * U_{n−1} * ⋯ * U_1. |
| Proof of Theorem 4.1 | `TopComb.MergeTrees.permRealization_insertLast` | proved | For the map κ^j from S_{k−1} to S_k of the proof, R(κ^j(σ)) = (k − j + 1) R(σ). |
| Section 4.2, expectations | `TopComb.MergeTrees.sum_mul_realizationLaw` | proved | Expectations of functions of R under the uniform distribution on S_n are expectations with respect to π_n. |
| Corollary 4.2 | `TopComb.MergeTrees.count_realizationMultiset_succ` | proved | The multiplicity function of Π_{k+1} is m_{k+1}(x) = ∑_{ab=x} 1_{[k+1]}(a) m_k(b). |
| Corollary 4.2, start | `TopComb.MergeTrees.realizationMultiset_one` | proved | Π_1 = {1}. |
| Corollary 4.2, multisets | `TopComb.MergeTrees.realizationMultiset_succ` | proved | Π_{k+1} is the multiset of the products ab with a ∈ {1, …, k + 1} and b ∈ Π_k. |
| Example 4.3 | `TopComb.MergeTrees.realizationMultiset_four` | proved | The multiset Π_4 of the realization numbers of S_4 is the one printed in Example 4.3. |
| Proposition 4.4 and Remark 3.21 | `TopComb.MergeTrees.uniformMean_permRealization` | proved | The mean of R under the uniform distribution on S_n is (n + 1)!/2^n. |
| Proposition 4.5 | `TopComb.MergeTrees.uniformMean_permRealization_sq` | proved | The mean of R² under the uniform distribution on S_n is (n + 1)(2n + 1)!/12^n. |
| Corollary 4.6 | `TopComb.MergeTrees.uniformVariance_permRealization` | proved | The variance of R under the uniform distribution on S_n is E(R²) − E(R)², and it equals the expression of Corollary 4.6. |
| Remark 4.7 | `TopComb.MergeTrees.sum_permRealization_pow_succ` | proved | The sum of R^p over S_{k+1} is (∑_{a=1}^{k+1} a^p) times the sum of R^p over S_k. |
| Proposition 4.8 | `TopComb.MergeTrees.uniformMean_log_permRealization` | proved | The mean of log R under the uniform distribution on S_n is ∑_{i=1}^n log(i!)/i. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MergeTrees.realizationNumber_eq_prod_index` | [Lean file](../../lib/TopComb/MergeTrees/RealizationNumber.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.realizationNumber_succ` | [Lean file](../../lib/TopComb/MergeTrees/RealizationNumber.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.realizationNumber_pos` | [Lean file](../../lib/TopComb/MergeTrees/RealizationNumber.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.HTree.card_barcode` | [Lean file](../../lib/TopComb/MergeTrees/Tree.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.HTree.fst_mem_leaves_of_mem_barcode` | [Lean file](../../lib/TopComb/MergeTrees/Tree.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.HTree.snd_mem_nodes_of_mem_finiteBars` | [Lean file](../../lib/TopComb/MergeTrees/Tree.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.HTree.Iso.barcode_eq` | [Lean file](../../lib/TopComb/MergeTrees/Tree.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.MergeTree.exists_strictBarcode_of_isGeneric` | [Lean file](../../lib/TopComb/MergeTrees/Tree.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.HTree.combEquivDef_iff` | [Lean file](../../lib/TopComb/MergeTrees/Combinatorial.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.MergeTree.combEquiv_mk_iff` | [Lean file](../../lib/TopComb/MergeTrees/Combinatorial.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.StrictBarcode.combEquiv_iff` | [Lean file](../../lib/TopComb/MergeTrees/Barcode.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.combEquiv_of_combType_eq` | [Lean file](../../lib/TopComb/MergeTrees/Combinatorial.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.realizationNumber_eq_permRealization` | [Lean file](../../lib/TopComb/MergeTrees/RealizationNumber.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.realizationNumber_eq_prod_leftInvVector` | [Lean file](../../lib/TopComb/MergeTrees/RealizationNumber.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.StrictBarcode.index_succ_eq_leftInv` | [Lean file](../../lib/TopComb/MergeTrees/Barcode.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.StrictBarcode.leftInvVector_eq_index` | [Lean file](../../lib/TopComb/MergeTrees/Barcode.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.realizationNumber_eq_of_combEquiv` | [Lean file](../../lib/TopComb/MergeTrees/RealizationNumber.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.leftInvVector_example32` | [Lean file](../../lib/TopComb/MergeTrees/RealizationNumber.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.leftInv_swap_zero_two` | [Lean file](../../lib/TopComb/MergeTrees/LeftInversion.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.leftInv_bijOn` | [Lean file](../../lib/TopComb/MergeTrees/LeftInversion.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.StrictBarcode.permType_smul` | [Lean file](../../lib/TopComb/MergeTrees/Barcode.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.StrictBarcode.birth_add_strictMono` | [Lean file](../../lib/TopComb/MergeTrees/Barcode.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.StrictBarcode.permType_convexComb` | [Lean file](../../lib/TopComb/MergeTrees/Barcode.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.StrictBarcode.permType_standard` | [Lean file](../../lib/TopComb/MergeTrees/Barcode.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.realizationNumber_standard` | [Lean file](../../lib/TopComb/MergeTrees/RealizationNumber.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.permRealization_lt_of_leftWeakLT` | [Lean file](../../lib/TopComb/MergeTrees/DeathSwap.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.permRealization_swap_mul` | [Lean file](../../lib/TopComb/MergeTrees/DeathSwap.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.inversions_swap_mul` | [Lean file](../../lib/TopComb/MergeTrees/DeathSwap.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.exists_inversions_lt_of_permRealization_eq` | [Lean file](../../lib/TopComb/MergeTrees/DeathSwap.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.card_combClassesOfType` | [Lean file](../../lib/TopComb/MergeTrees/Combinatorial.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.card_combClasses` | [Lean file](../../lib/TopComb/MergeTrees/MaxChains.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.card_combClasses_eq_sum` | [Lean file](../../lib/TopComb/MergeTrees/MaxChains.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.sum_permRealization` | [Lean file](../../lib/TopComb/MergeTrees/RealizationLaw.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.StandardMergeTree.toCombClass_injective` | [Lean file](../../lib/TopComb/MergeTrees/MaxChains.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.StandardMergeTree.toCombClass_surjective` | [Lean file](../../lib/TopComb/MergeTrees/MaxChains.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.flag_standardMergeTreeEquivFlag` | [Lean file](../../lib/TopComb/MergeTrees/MaxChains.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.chain_treeOf` | [Lean file](../../lib/TopComb/MergeTrees/MaxChains.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.isStandard_treeOf` | [Lean file](../../lib/TopComb/MergeTrees/MaxChains.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.HTree.iso_of_chain_eq` | [Lean file](../../lib/TopComb/MergeTrees/LevelPartitions.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.card_standardMergeTree` | [Lean file](../../lib/TopComb/MergeTrees/MaxChains.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.card_flag_finpartition` | [Lean file](../../lib/TopComb/MergeTrees/PartitionChains.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.StandardMergeTree.isGeneric` | [Lean file](../../lib/TopComb/MergeTrees/MaxChains.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.card_flag_finpartition_four` | [Lean file](../../lib/TopComb/MergeTrees/PartitionChains.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.realizationLaw_eq_mul` | [Lean file](../../lib/TopComb/MergeTrees/RealizationLaw.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.realizationLaw_one` | [Lean file](../../lib/TopComb/MergeTrees/RealizationLaw.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.realizationLaw_eq_prod` | [Lean file](../../lib/TopComb/MergeTrees/RealizationLaw.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.permRealization_insertLast` | [Lean file](../../lib/TopComb/MergeTrees/LeftInversion.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.sum_mul_realizationLaw` | [Lean file](../../lib/TopComb/MergeTrees/RealizationLaw.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.count_realizationMultiset_succ` | [Lean file](../../lib/TopComb/MergeTrees/RealizationLaw.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.realizationMultiset_one` | [Lean file](../../lib/TopComb/MergeTrees/RealizationLaw.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.realizationMultiset_succ` | [Lean file](../../lib/TopComb/MergeTrees/RealizationLaw.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.realizationMultiset_four` | [Lean file](../../lib/TopComb/MergeTrees/RealizationLaw.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.uniformMean_permRealization` | [Lean file](../../lib/TopComb/MergeTrees/RealizationLaw.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.uniformMean_permRealization_sq` | [Lean file](../../lib/TopComb/MergeTrees/RealizationLaw.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.uniformVariance_permRealization` | [Lean file](../../lib/TopComb/MergeTrees/RealizationLaw.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.sum_permRealization_pow_succ` | [Lean file](../../lib/TopComb/MergeTrees/RealizationLaw.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |
| `TopComb.MergeTrees.uniformMean_log_permRealization` | [Lean file](../../lib/TopComb/MergeTrees/RealizationLaw.lean) | [Audit](../../lib/Audit/MergeTreesLaw.lean) |

## Differences from the paper

Proposition 2.20 is formalized for all merge trees of Definition 2.2, generic or not. A strict
barcode may have a birth equal to a death, as {[0, ∞), [1, 2), [2, 3)}. Its only realizing merge
tree has a leaf and an internal node at height 2, so no generic merge tree realizes it, while the
product of the indices is 1. If all endpoints of the barcode are distinct, every realizing merge
tree is generic.

The barcode of a merge tree is the multiset of the pairs given by the Elder rule. A leaf at the
height of its parent gives a pair (b, b), and strict barcodes have b < d, so such trees do not
realize them. With the barcode of the persistence module of Example 2.17, where empty bars do not
appear, the weak inequality of Definition 2.2 would allow any number of such leaves, and the number
of realizing trees would be infinite.

In Definition 3.1 the left inversion vector of a barcode is read as l_i(B) = #{j < i : d_j > d_i},
with the essential bar j = 0 included, as in Example 3.2 and Lemma 3.4. With the printed condition j
≤ i every entry would be larger by one. The version for permutations, #{j ≤ i : σ(j) ≥ σ(i)}, is as
printed.

The permutation type sends i to the rank of d_i among the deaths, as in the words "maps birth order
to death order", Figures 9 and 11 and Lemma 3.4. The bracket [i_1 … i_n] with d_{i_1} < ⋯ < d_{i_n}
in Definition 2.23 lists the inverse permutation. Example 3.2 does not distinguish the two, since [3
2 1 4] is an involution.

Lemma 3.12 is formalized for the left weak order: σ < σ′ if σ′ = τ_{i_k} ⋯ τ_{i_1} σ and each factor
adds one inversion. This is the order of Example 3.11 and Figure 9. Definition 3.10 as printed asks
for some such word and a smaller length; since the elementary transpositions generate S_n, this is a
comparison of lengths, for which the strict increase of R does not hold: [1 4 2 3] and [2 3 4 1] =
τ₃τ₁τ₂[1 4 2 3] have lengths 2 and 3 and both have R = 4. In the strong Bruhat order the increase
does not hold either: [2 1 4 3] < [2 3 4 1] with R = 4 for both.

In the proof of Lemma 3.12 the factor is (l_v(σ) + 1)/l_v(σ) at the position v = σ⁻¹(i + 1) of the
value i + 1, in place of l_{i+1}(σ). For σ = [1 3 2] and τ₁σ = [2 3 1] the realization number goes
from 2 to 3.

In Theorem 4.1, μ_k is the uniform distribution on S_k. In Corollary 4.2 the multiplicity function
in the sum is m_{i−1}. Expectations are finite averages over S_n.

Proposition 2.20 is proved by removing the bar with the largest birth, which is the induction of
Lemma 3.3 of arXiv:2010.11620; the sketch in the paper attaches the bars in the order of their
deaths.

Lemma 3.17 is proved without the paths of merge trees of Lemma 3.15: merge trees realizing barcodes
of the same type are carried to each other by replacing births and deaths, and the combinatorial
classes of the realizers of one barcode are counted by Proposition 2.20.

In Theorem 3.19 the tree of a maximal chain is built from the leaves upwards, in place of the merge
tree of a function on the simplex. The number of maximal chains is proved as the product of binomial
coefficients in the proof, without the citation of Erdős and Moon. The sum formula is proved
separately with the maps κ^j of the proof of Theorem 4.1, and the number of classes is then equal to
it.


## Not formalized

- Merge trees are encoded as binary trees with real heights, up to exchanging the two children of a
  node. That this isomorphism agrees with height-preserving isomorphism of the underlying rooted
  graphs, and that every merge tree of Definition 2.2 is represented in this way, is not formalized.
- The Elder rule is the definition of the barcode of a merge tree. That it gives the barcode of the
  persistence module of the sublevel sets (Example 2.17) is not formalized; Theorem 2.15 of
  Crawley-Boevey is cited in the paper and not used.
- Propositions 2.12 and 3.23 on phylogenetic trees and the count (2n − 1)!! of phylogenetic trees;
  Example 3.22 has only the number (2n − 1)!! = 15.
- Lemma 3.15 on paths of merge trees in the interleaving distance, Remark 3.7 on continuity of the
  straight-line paths, and Remark 3.14 on discrete Morse theory.
- Section 4.1 on random barcodes, the figures, and the experiments with neuronal data.

## Sources consulted

- arXiv:2107.11212v2 (full text)
