# An eigenvalue interlacing approach to Garland's method

Alan Lew, *An eigenvalue interlacing approach to Garland's method*, preprint (2025).

Source: arXiv:2508.17279 — https://arxiv.org/abs/2508.17279

Formalized in this collection; the authors of the paper were not involved.

Garland's method bounds the smallest eigenvalue of a weighted Laplacian of a simplicial complex by
the smallest eigenvalues of Laplacians of links. The paper extends this to all eigenvalues and
bounds the Betti numbers by the number of small eigenvalues of the links. Theorems 1.1 and 1.3,
Corollaries 1.2 and 1.4, Lemma 1.5, Theorem 4.1, Corollary 4.2, Proposition 4.7 and the case of the
weight one.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 (Garland) | `TopComb.Laplacian.hasSpectralBound_facetWeight_of_links` | proved | For a pure complex, a common lower bound for the eigenvalues of the Laplacians of the links of the ℓ-dimensional faces gives a lower bound for the eigenvalues of the Laplacian in degree k. |
| Corollary 1.2 (Garland) | `TopComb.Laplacian.hZero_of_links_facetWeight` | proved | If all eigenvalues for the links are greater than (ℓ + 1)(d - k)/(k + 1), the reduced homology in degree k with real coefficients vanishes. |
| Theorem 1.3 | `TopComb.Laplacian.sub_le_mul_increasingEigenvalues_facetWeight` | proved | The i-th smallest eigenvalue of the Laplacian of a pure complex is bounded from below by the i-th smallest eigenvalue of the direct sum of the Laplacians of the links, for all i. |
| Corollary 1.4 | `TopComb.Laplacian.finrank_redHom_le_sum_eigenvalueCount_facetWeight` | proved | The k-th Betti number of a pure complex is at most the number of eigenvalues for the links that are at most (ℓ + 1)(d - k)/(k + 1). |
| Lemma 1.5, smallest eigenvalues | `TopComb.Laplacian.eigenvalues₀_rev_le_localToGlobal` | proved | The k-th smallest eigenvalue of a matrix that is composed of local symmetric matrices is at least the k-th smallest eigenvalue of their direct sum. |
| Lemma 1.5, largest eigenvalues | `TopComb.Laplacian.eigenvalues₀_localToGlobal_le` | proved | The k-th largest eigenvalue of such a matrix is at most the k-th largest eigenvalue of the direct sum. |
| Theorem 2.1, largest eigenvalues | `TopComb.Laplacian.eigenvalues₀_conjTranspose_mul_mul_le` | proved | For S*S = 1 the i-th largest eigenvalue of S*AS is at most that of the Hermitian matrix A. |
| Section 1, spectrum of a direct sum | `TopComb.Laplacian.charpoly_directSum` | proved | The characteristic polynomial of a direct sum of matrices is the product of the characteristic polynomials. |
| Theorem 4.1 | `TopComb.Laplacian.sub_le_mul_increasingEigenvalues_laplacian` | proved | The form of Theorem 1.3 for a complex with an arbitrary positive weight on the faces. |
| Corollary 4.2 | `TopComb.Laplacian.finrank_redHom_le_sum_eigenvalueCount` | proved | The form of Corollary 1.4 for an arbitrary positive weight. |
| Proposition 4.7 | `TopComb.Laplacian.mul_eigenvalues_up_le` | proved | An upper bound for the i-th largest eigenvalue of the up Laplacian by the eigenvalues of the up Laplacians of the links. |
| Section 4, the weight one | `TopComb.Laplacian.sub_le_mul_increasingEigenvalues_counting` | proved | The form of Theorem 1.3 for the Laplacian without weights. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Laplacian.hasSpectralBound_facetWeight_of_links` | [Lean file](../../lib/TopComb/Laplacian/GarlandInterlacingPure.lean) | [Audit](../../lib/Audit/GarlandInterlacing.lean) |
| `TopComb.Laplacian.hZero_of_links_facetWeight` | [Lean file](../../lib/TopComb/Laplacian/GarlandInterlacingPure.lean) | [Audit](../../lib/Audit/GarlandInterlacing.lean) |
| `TopComb.Laplacian.sub_le_mul_increasingEigenvalues_facetWeight` | [Lean file](../../lib/TopComb/Laplacian/GarlandInterlacingPure.lean) | [Audit](../../lib/Audit/GarlandInterlacing.lean) |
| `TopComb.Laplacian.finrank_redHom_le_sum_eigenvalueCount_facetWeight` | [Lean file](../../lib/TopComb/Laplacian/GarlandInterlacingPure.lean) | [Audit](../../lib/Audit/GarlandInterlacing.lean) |
| `TopComb.Laplacian.eigenvalues₀_rev_le_localToGlobal` | [Lean file](../../lib/TopComb/Laplacian/DirectSumSpectrum.lean) | [Audit](../../lib/Audit/GarlandInterlacing.lean) |
| `TopComb.Laplacian.eigenvalues₀_localToGlobal_le` | [Lean file](../../lib/TopComb/Laplacian/DirectSumSpectrum.lean) | [Audit](../../lib/Audit/GarlandInterlacing.lean) |
| `TopComb.Laplacian.eigenvalues₀_conjTranspose_mul_mul_le` | [Lean file](../../lib/TopComb/Laplacian/Compression.lean) | [Audit](../../lib/Audit/GarlandInterlacing.lean) |
| `TopComb.Laplacian.charpoly_directSum` | [Lean file](../../lib/TopComb/Laplacian/DirectSumSpectrum.lean) | [Audit](../../lib/Audit/GarlandInterlacing.lean) |
| `TopComb.Laplacian.sub_le_mul_increasingEigenvalues_laplacian` | [Lean file](../../lib/TopComb/Laplacian/GarlandInterlacing.lean) | [Audit](../../lib/Audit/GarlandInterlacing.lean) |
| `TopComb.Laplacian.finrank_redHom_le_sum_eigenvalueCount` | [Lean file](../../lib/TopComb/Laplacian/GarlandInterlacing.lean) | [Audit](../../lib/Audit/GarlandInterlacing.lean) |
| `TopComb.Laplacian.mul_eigenvalues_up_le` | [Lean file](../../lib/TopComb/Laplacian/GarlandInterlacing.lean) | [Audit](../../lib/Audit/GarlandInterlacing.lean) |
| `TopComb.Laplacian.sub_le_mul_increasingEigenvalues_counting` | [Lean file](../../lib/TopComb/Laplacian/GarlandInterlacingPure.lean) | [Audit](../../lib/Audit/GarlandInterlacing.lean) |

## Differences from the paper

The Laplacians are self-adjoint operators on cochains with weighted inner products, in place of
matrices. The direct sum over the links is the orthogonal sum of these operators.

In Theorem 1.1 the minimum over the links is replaced by an arbitrary common lower bound, which is
equivalent.

The conditions k ≤ d and on the dimension of the links are not needed.


## Not formalized

- The remark on the work of Babson and Welker.

## Sources consulted

- arXiv:2508.17279v1 (full text)
