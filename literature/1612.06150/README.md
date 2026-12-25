# Homomorphisms preserving neural ideals

R. Amzi Jeffs, Mohamed Omar, Nora Youngs, *Homomorphisms preserving neural ideals*, Journal of Pure
and Applied Algebra 222(11), 3470–3482 (2018).

Source: arXiv:1612.06150 — https://arxiv.org/abs/1612.06150

Formalized in this collection; the authors of the paper were not involved.

The ring homomorphisms that map neural ideals to neural ideals are the compositions of permutations,
restrictions and bit flips; their effect on codes, realizations and canonical forms. All numbered
main results.

Formalization: TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.10 | `TopComb.NeuralIdeal.preservesNeuralIdeals_iff_exists_comp` | proved | Classification of the homomorphisms that preserve neural ideals. |
| Theorem 2.13 (permutations) | `TopComb.NeuralIdeal.image_neuralIdeal_permMap` | proved | Image of a neural ideal under a permutation of the variables. |
| Theorem 2.13 (bit flips) | `TopComb.NeuralIdeal.image_neuralIdeal_bitFlip` | proved | Image under a bit flip. |
| Theorem 2.13 (restrictions) | `TopComb.NeuralIdeal.image_neuralIdeal_restrictionMap` | proved | Image under a restriction. |
| Theorem 2.15 (i) | `TopComb.NeuralIdeal.fieldCode_permCode` | proved | Realization of the permuted code. |
| Theorem 2.15 (ii) | `TopComb.NeuralIdeal.fieldCode_bitFlipCode` | proved | Realization of the flipped code. |
| Theorem 2.15 (iii) | `TopComb.NeuralIdeal.fieldCode_restrictCode` | proved | Realization of the restricted code. |
| Theorem 2.17 | `TopComb.NeuralIdeal.PreservesNeuralIdeals.canonicalForm_subset` | proved | The canonical form of the image is contained in the image of the canonical form. |
| Theorem 2.17 (equality) | `TopComb.NeuralIdeal.canonicalForm_permMap_comp_bitFlip` | proved | Equality for permutations and bit flips. |
| Lemma 3.1 | `TopComb.NeuralIdeal.preservesNeuralIdeals_iff` | proved | A ring homomorphism preserves neural ideals iff it is surjective and maps pseudomonomials to pseudomonomials or zero. |
| Lemma 3.3 | `TopComb.NeuralIdeal.PreservesNeuralIdeals.map_X` | proved | For every j there is a unique i such that x_i is mapped to x_j or 1 − x_j; the other variables have constant images. |
| Corollary 3.4 | `TopComb.NeuralIdeal.PreservesNeuralIdeals.exists_image_eq` | proved | Every neural ideal is the image of a neural ideal under a homomorphism that preserves neural ideals. |
| Corollary 5.2 (permutations) | `TopComb.NeuralIdeal.IsConvexCode.permCode` | proved | Permutations keep convexity. |
| Corollary 5.2 (restrictions) | `TopComb.NeuralIdeal.IsConvexCode.restrictCode` | proved | Restrictions keep convexity. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.NeuralIdeal.preservesNeuralIdeals_iff_exists_comp` | [Lean file](../../lib/TopComb/NeuralIdeal/Homomorphisms.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.image_neuralIdeal_permMap` | [Lean file](../../lib/TopComb/NeuralIdeal/Homomorphisms.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.image_neuralIdeal_bitFlip` | [Lean file](../../lib/TopComb/NeuralIdeal/Homomorphisms.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.image_neuralIdeal_restrictionMap` | [Lean file](../../lib/TopComb/NeuralIdeal/Homomorphisms.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.fieldCode_permCode` | [Lean file](../../lib/TopComb/NeuralIdeal/Homomorphisms.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.fieldCode_bitFlipCode` | [Lean file](../../lib/TopComb/NeuralIdeal/Homomorphisms.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.fieldCode_restrictCode` | [Lean file](../../lib/TopComb/NeuralIdeal/Homomorphisms.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.PreservesNeuralIdeals.canonicalForm_subset` | [Lean file](../../lib/TopComb/NeuralIdeal/Homomorphisms.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.canonicalForm_permMap_comp_bitFlip` | [Lean file](../../lib/TopComb/NeuralIdeal/Homomorphisms.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.preservesNeuralIdeals_iff` | [Lean file](../../lib/TopComb/NeuralIdeal/Homomorphisms.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.PreservesNeuralIdeals.map_X` | [Lean file](../../lib/TopComb/NeuralIdeal/Homomorphisms.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.PreservesNeuralIdeals.exists_image_eq` | [Lean file](../../lib/TopComb/NeuralIdeal/Homomorphisms.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.IsConvexCode.permCode` | [Lean file](../../lib/TopComb/NeuralIdeal/Homomorphisms.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.IsConvexCode.restrictCode` | [Lean file](../../lib/TopComb/NeuralIdeal/Homomorphisms.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |

## Differences from the paper

In Theorem 2.15 (i) the family that realizes λ(C) is U_{λ⁻¹(1)}, …, U_{λ⁻¹(n)}; the printed family
U_{λ(1)}, …, U_{λ(n)} realizes λ⁻¹(C). For λ = (1 2 3) and C = {1} the two codes are {2} and {3}.

The hypothesis m ≥ 1 is not needed.


## Not formalized

- Examples and the discussion of algorithms.

## Sources consulted

- https://arxiv.org/abs/1612.06150v1 (TeX, under the title “Neural Ideal Preserving Homomorphisms”:
  Theorems 2.10, 2.13, 2.15, 2.17, Lemmas 3.1 and 3.3, Corollaries 3.4 and 5.2)
