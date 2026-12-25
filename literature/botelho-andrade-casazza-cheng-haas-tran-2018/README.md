# Phase retrieval by hyperplanes

S. Botelho-Andrade, P. G. Casazza, D. Cheng, J. Haas, T. T. Tran, *Phase retrieval by hyperplanes*,
Frames and Harmonic Analysis, Contemporary Mathematics 706 (2018).

Source: arXiv:1703.02678 — https://arxiv.org/abs/1703.02678

Formalized in this collection; the authors of the paper were not involved.

Compares phase retrieval by vectors with phase retrieval by their orthogonal hyperplanes, and
determines the least number of hyperplanes needed in dimension four. All results of Sections 2 to 4
proved in the paper, with the two quoted criteria.

Formalization: lib/TopComb/PhaseRetrieval.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.1 | `TopComb.PhaseRetrieval.subspacesDoPR_iff_span` | proved | Subspaces do phase retrieval if and only if the projections of every nonzero vector span. |
| Theorem 2.7 | `TopComb.PhaseRetrieval.linesDoPR_iff_complement` | proved | Vectors do phase retrieval if and only if they have the complement property. |
| Proposition 2.10 | `TopComb.PhaseRetrieval.subspacesDoPR_orthogonal_iff` | proved | If subspaces do phase retrieval, their complements do phase retrieval if and only if they do norm retrieval. |
| Proposition 3.2 | `TopComb.PhaseRetrieval.tight_iff_sum_starProjection` | proved | Orthonormal bases scaled by a_i form an A-tight frame if and only if the sum of the a_i²P_i is A times the identity. |
| Proposition 3.3 | `TopComb.PhaseRetrieval.doNR_and_orthogonal_doNR` | proved | For proper subspaces satisfying this equation, the subspaces and their complements do norm retrieval. |
| Corollary 3.4 | `TopComb.PhaseRetrieval.subspacesDoPR_iff_orthogonal_of_tight` | proved | For such subspaces phase retrieval is equivalent to phase retrieval by the complements. |
| Corollary 3.5 | `TopComb.PhaseRetrieval.linesDoPR_iff_hyperplanes_of_scalable` | proved | A scalable frame in dimension at least two does phase retrieval if and only if its hyperplanes do. |
| Examples 3.6 and 3.8, Corollary 3.7 | `TopComb.PhaseRetrieval.exists_linesDoPR_not_hyperplanesDoNR` | proved | For d ≥ 3 there are 2d-1 vectors that do phase retrieval and whose hyperplanes do not do norm retrieval. |
| Example 3.9 | `TopComb.PhaseRetrieval.exists_hyperplanesDoPR_not_linesDoPR_three` | proved | Five vectors in ℝ³ that do not do phase retrieval, with hyperplanes that do; the hyperplanes are those of the paper. |
| Theorem 4.1 | `TopComb.PhaseRetrieval.le_card_of_hyperplanesDoPR` | proved | At least 2d-2 hyperplanes are needed for phase retrieval. |
| Theorem 4.1, full spark | `TopComb.PhaseRetrieval.linearIndependent_of_hyperplanesDoPR` | proved | If 2d-2 hyperplanes do phase retrieval, any d normal vectors are linearly independent. |
| Theorem 4.2 and Corollary 4.3 | `TopComb.PhaseRetrieval.exists_hyperplanesDoPR_four` | proved | Six hyperplanes in ℝ⁴ do phase retrieval while their normal vectors do not; other normal vectors than in the paper are used, with a sum-of-squares proof. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PhaseRetrieval.subspacesDoPR_iff_span` | [Lean file](../../lib/TopComb/PhaseRetrieval/Subspaces.lean) | [Audit](../../lib/Audit/PhaseRetrievalHyperplanes.lean) |
| `TopComb.PhaseRetrieval.linesDoPR_iff_complement` | [Lean file](../../lib/TopComb/PhaseRetrieval/Subspaces.lean) | [Audit](../../lib/Audit/PhaseRetrievalHyperplanes.lean) |
| `TopComb.PhaseRetrieval.subspacesDoPR_orthogonal_iff` | [Lean file](../../lib/TopComb/PhaseRetrieval/Subspaces.lean) | [Audit](../../lib/Audit/PhaseRetrievalHyperplanes.lean) |
| `TopComb.PhaseRetrieval.tight_iff_sum_starProjection` | [Lean file](../../lib/TopComb/PhaseRetrieval/Subspaces.lean) | [Audit](../../lib/Audit/PhaseRetrievalHyperplanes.lean) |
| `TopComb.PhaseRetrieval.doNR_and_orthogonal_doNR` | [Lean file](../../lib/TopComb/PhaseRetrieval/Subspaces.lean) | [Audit](../../lib/Audit/PhaseRetrievalHyperplanes.lean) |
| `TopComb.PhaseRetrieval.subspacesDoPR_iff_orthogonal_of_tight` | [Lean file](../../lib/TopComb/PhaseRetrieval/Subspaces.lean) | [Audit](../../lib/Audit/PhaseRetrievalHyperplanes.lean) |
| `TopComb.PhaseRetrieval.linesDoPR_iff_hyperplanes_of_scalable` | [Lean file](../../lib/TopComb/PhaseRetrieval/Subspaces.lean) | [Audit](../../lib/Audit/PhaseRetrievalHyperplanes.lean) |
| `TopComb.PhaseRetrieval.exists_linesDoPR_not_hyperplanesDoNR` | [Lean file](../../lib/TopComb/PhaseRetrieval/HyperplaneExamples.lean) | [Audit](../../lib/Audit/PhaseRetrievalHyperplanes.lean) |
| `TopComb.PhaseRetrieval.exists_hyperplanesDoPR_not_linesDoPR_three` | [Lean file](../../lib/TopComb/PhaseRetrieval/HyperplaneExamples.lean) | [Audit](../../lib/Audit/PhaseRetrievalHyperplanes.lean) |
| `TopComb.PhaseRetrieval.le_card_of_hyperplanesDoPR` | [Lean file](../../lib/TopComb/PhaseRetrieval/Subspaces.lean) | [Audit](../../lib/Audit/PhaseRetrievalHyperplanes.lean) |
| `TopComb.PhaseRetrieval.linearIndependent_of_hyperplanesDoPR` | [Lean file](../../lib/TopComb/PhaseRetrieval/Subspaces.lean) | [Audit](../../lib/Audit/PhaseRetrievalHyperplanes.lean) |
| `TopComb.PhaseRetrieval.exists_hyperplanesDoPR_four` | [Lean file](../../lib/TopComb/PhaseRetrieval/HyperplaneExamples.lean) | [Audit](../../lib/Audit/PhaseRetrievalHyperplanes.lean) |

## Differences from the paper

Theorem 4.2 uses other normal vectors, for which a sum of squares replaces a Gröbner basis
computation.

The examples of vectors whose hyperplanes do not do phase retrieval are given for every d ≥ 3; for d
= 2 there are none.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- https://arxiv.org/abs/1703.02678
