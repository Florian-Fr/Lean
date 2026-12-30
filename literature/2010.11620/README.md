# From trees to barcodes and back again: theoretical and statistical perspectives

Lida Kanari, Adélie Garin, Kathryn Hess, *From trees to barcodes and back again: theoretical and
statistical perspectives*, arXiv (2020).

Source: arXiv:2010.11620 — https://arxiv.org/abs/2010.11620

Formalized in this collection; the authors of the paper were not involved.

The Topological Morphology Descriptor assigns a barcode to a tree embedded in space, such as a
neuron, and the Topological Neuron Synthesis is a stochastic algorithm that grows a tree from a
barcode. The paper classifies strict barcodes by the permutation of the deaths with respect to the
births, and counts the combinatorial types of trees with a given barcode: the tree-realization
number is the product of the indices of the bars, the numbers of bars that contain them. It
describes how this number changes when a bar is added or two consecutive deaths are exchanged,
proves two stability results for the synthesis under a model with exponential noise, and studies
tree realizations of neuronal data computationally. Section 3: Lemmas 3.1, 3.2 and 3.3 and
Proposition 3.5, and the equivalence of strict barcodes of Section 2.2. Proposition 3.5 (2) is
formalized with the index of the bar i_k. The statements are proved for merge trees with the Elder
rule and the same intervals, as in arXiv:2107.11212. Section 4 (stability of the synthesis) and the
computational Section 5 are not part of the formalization.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Section 2.2, equivalence of strict barcodes | `TopComb.MergeTrees.StrictBarcode.combEquiv_iff` | proved | Two strict barcodes have the same permutation type if and only if their deaths occur in the same order. |
| Lemma 3.1 | `TopComb.MergeTrees.combTypes_eq_iff` | proved | Two strict barcodes with the same number of bars are equivalent if and only if the sets of combinatorial classes of their tree realizations are equal. |
| Lemma 3.2 | `TopComb.MergeTrees.realizationNumber_eq_prod_index` | proved | The tree-realization number of a strict barcode is the product of the indices of its bars other than the first. |
| Lemma 3.2, classes | `TopComb.MergeTrees.card_combTypes` | proved | The number of combinatorial classes of tree realizations of a strict barcode is the number of trees up to isomorphism that realize it. |
| Section 3.2, index | `TopComb.MergeTrees.StrictBarcode.index_eq_card` | proved | The index of a bar, the number of other bars that contain it, is #{j : b_j < b_i, d_i < d_j}. |
| Lemma 3.3 | `TopComb.MergeTrees.realizationNumber_eq_mul_card` | proved | If a bar with the largest birth is added and exactly k bars die after it, the tree-realization number is multiplied by k. |
| Lemma 3.3, index form | `TopComb.MergeTrees.realizationNumber_succ` | proved | Adding a bar with the largest birth multiplies the tree-realization number by the index of the new bar. |
| Section 3.2, equivalent barcodes | `TopComb.MergeTrees.realizationNumber_eq_of_combEquiv` | proved | Equivalent strict barcodes have the same tree-realization number. |
| Proposition 3.5 (1), indices | `TopComb.MergeTrees.StrictBarcode.IsDeathSwap.index_of_isDeathSwap_of_lt` | proved | If two consecutive deaths d_{i_k} > d_{i_{k+1}} with i_k < i_{k+1} are exchanged, the index of the bar i_{k+1} drops by one and the index of the bar i_k does not change. |
| Proposition 3.5 (1) | `TopComb.MergeTrees.StrictBarcode.IsDeathSwap.realizationNumber_of_isDeathSwap_of_lt` | proved | In this case TRN(B′) = TRN(B)(index_{i_{k+1}}(B) − 1)/index_{i_{k+1}}(B). |
| Proposition 3.5 (2), indices | `TopComb.MergeTrees.StrictBarcode.IsDeathSwap.index_of_isDeathSwap_of_gt` | proved | If two consecutive deaths d_{i_k} > d_{i_{k+1}} with i_k > i_{k+1} are exchanged, the index of the bar i_k grows by one and the index of the bar i_{k+1} does not change. |
| Proposition 3.5 (2) | `TopComb.MergeTrees.StrictBarcode.IsDeathSwap.realizationNumber_of_isDeathSwap_of_gt` | proved | In this case TRN(B′) = TRN(B)(index_{i_k}(B) + 1)/index_{i_k}(B). |
| Proposition 3.5, other bars | `TopComb.MergeTrees.StrictBarcode.IsDeathSwap.index_of_isDeathSwap_of_ne` | proved | The indices of all other bars do not change. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MergeTrees.StrictBarcode.combEquiv_iff` | [Lean file](../../lib/TopComb/MergeTrees/Barcode.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.combTypes_eq_iff` | [Lean file](../../lib/TopComb/MergeTrees/Combinatorial.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.realizationNumber_eq_prod_index` | [Lean file](../../lib/TopComb/MergeTrees/RealizationNumber.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.card_combTypes` | [Lean file](../../lib/TopComb/MergeTrees/Combinatorial.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.StrictBarcode.index_eq_card` | [Lean file](../../lib/TopComb/MergeTrees/Barcode.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.realizationNumber_eq_mul_card` | [Lean file](../../lib/TopComb/MergeTrees/RealizationNumber.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.realizationNumber_succ` | [Lean file](../../lib/TopComb/MergeTrees/RealizationNumber.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.realizationNumber_eq_of_combEquiv` | [Lean file](../../lib/TopComb/MergeTrees/RealizationNumber.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.StrictBarcode.IsDeathSwap.index_of_isDeathSwap_of_lt` | [Lean file](../../lib/TopComb/MergeTrees/DeathSwap.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.StrictBarcode.IsDeathSwap.realizationNumber_of_isDeathSwap_of_lt` | [Lean file](../../lib/TopComb/MergeTrees/DeathSwap.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.StrictBarcode.IsDeathSwap.index_of_isDeathSwap_of_gt` | [Lean file](../../lib/TopComb/MergeTrees/DeathSwap.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.StrictBarcode.IsDeathSwap.realizationNumber_of_isDeathSwap_of_gt` | [Lean file](../../lib/TopComb/MergeTrees/DeathSwap.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |
| `TopComb.MergeTrees.StrictBarcode.IsDeathSwap.index_of_isDeathSwap_of_ne` | [Lean file](../../lib/TopComb/MergeTrees/DeathSwap.lean) | [Audit](../../lib/Audit/MergeTreesRealization.lean) |

## Differences from the paper

In Proposition 3.5 (2) the index that changes is the index of the bar i_k, as the proof of the paper
gives by exchanging the roles of B and B′ in (1); the printed statement names the bar i_{k+1}, whose
index does not change. For births 0, 1, 2, 3 and deaths ∞, 4, 6, 5, exchanging the deaths of the
bars 3 and 1 changes the indices from (1, 1, 2) to (1, 1, 3) and the tree-realization number from 2
to 3.

The paper counts geometric trees in ℝ³ up to combinatorial type, with births at bifurcations and
deaths at terminations measured from the root. The formal statements are about merge trees with the
Elder rule, as in arXiv:2107.11212, with the same intervals; the first bar is infinite. The count
depends only on the containments between the bars, which are the same in both settings. The passage
from geometric trees to merge trees, by reversing the heights, is not formalized.

Combinatorial classes of trees are labelled: two trees are in the same class if an isomorphism
preserves the order of the leaves and the order of the internal nodes, as in Definition 2.6 of
arXiv:2107.11212. Without labels Lemma 3.1 would not hold: for two finite bars there is only one
rooted binary tree with three leaves.

Merge trees are counted with heights that increase weakly towards the root, and the barcode is the
multiset of the pairs given by the Elder rule, so that a leaf at the height of its parent gives a
pair (b, b). Strict barcodes have b < d, so such trees do not realize them.

Lemma 3.2 is proved by the recursion on the number of bars of the paper, which is Lemma 3.3:
removing the bar with the largest birth, its leaf can be attached exactly to the branches of the
bars that contain it.


## Not formalized

- Lemmas 4.1 and 4.2 and Remark 4.3 on the stability of the Topological Neuron Synthesis under
  exponential noise, and the algorithms TMD and TNS on geometric trees.
- Merge trees are encoded as binary trees with real heights, up to exchanging the two children of a
  node. That this isomorphism agrees with isomorphism of the underlying rooted trees with heights,
  and that every tree is represented in this way, is not formalized.
- Examples 3.4 and 3.6, the remark that the largest tree-realization number with n + 1 bars is n!,
  the Cayley graphs of Figures 8 and 9, and the computational Section 5.

## Sources consulted

- arXiv:2010.11620v2 (full text)
