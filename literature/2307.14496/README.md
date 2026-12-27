# Laplacian eigenvalues of independence complexes via additive compound matrices

Alan Lew, *Laplacian eigenvalues of independence complexes via additive compound matrices*, Discrete
Analysis 2024:15, 17 pp..

Source: arXiv:2307.14496 — https://arxiv.org/abs/2307.14496

Formalized in this collection; the authors of the paper were not involved.

The eigenvalues of the Laplacians of the independence complex of a graph are bounded from below by
sums of eigenvalues of the graph Laplacian. This gives bounds for the Betti numbers and for the
homological connectivity of the independence complex. Theorems 1.1 to 1.4, Corollary 1.5, Theorems
1.6 and 1.7, Theorems 2.4, 2.5, 3.2, Proposition 4.1, Theorem 5.1 and Proposition 5.2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 (Aharoni, Berger, Meshulam) | `TopComb.Laplacian.card_sub_le_nthSmallest_indep` | proved | The smallest eigenvalue of the Laplacian of I(G) in degree k is at least \|V\| - (k + 1)λ, where λ is the largest eigenvalue of the Laplacian of G. |
| Theorem 1.2 (Aharoni, Berger, Meshulam) | `TopComb.Laplacian.card_div_le_homologicalConnectivity_indep` | proved | The homological connectivity of I(G) is at least \|V\|/λ. |
| Theorem 1.3 | `TopComb.Laplacian.nthSmallest_vertexLaplacian_indep` | proved | For vertex weights w ≥ 0 the i-th smallest eigenvalue in degree k is at least the total weight minus the i-th largest sum of k + 1 eigenvalues of the weighted Laplacian matrix of G. |
| Theorem 1.3 for cochains | `TopComb.Laplacian.increasingEigenvalues_laplacian_indep` | proved | The same for the Laplace operator on the cochains, for positive weights. |
| Theorem 1.4 | `TopComb.Laplacian.finrank_redHom_indep_le` | proved | The k-th Betti number of I(G) is at most the number of sets of k + 1 indices for which the sum of the eigenvalues is at least the total weight. |
| Corollary 1.5 | `TopComb.Laplacian.iInf_le_homologicalConnectivity_indep` | proved | The homological connectivity of I(G) is at least the smallest m such that the m largest eigenvalues have at least the total weight as their sum. |
| Theorem 1.6 | `TopComb.Laplacian.fractionalQuadraticPackingNumber_le_homologicalConnectivity` | proved | The homological connectivity of I(G) is at least the fractional quadratic packing number of G. |
| Theorem 1.7 | `TopComb.Laplacian.finrank_redHom_indep_le_of_isVectorRepresentation` | proved | A vector representation of G and a function f ≥ 0 on the vertices give a bound for the k-th Betti number of I(G). |
| Theorem 2.4 | `TopComb.AdditiveCompound.charpoly_additiveCompound` | proved | The eigenvalues of the k-th additive compound of a matrix are the sums of k eigenvalues of the matrix. |
| Theorem 2.5 | `TopComb.AdditiveCompound.toMatrix_lieMap` | proved | The entries of the additive compound, as the matrix of a derivation of the exterior power. |
| Theorem 3.2 | `TopComb.Laplacian.nthSmallest_vertexLaplacian_cliqueFaces` | proved | The bound for all eigenvalues of the Laplacians of a clique complex. |
| Proposition 4.1 | `TopComb.Laplacian.finrank_redHom_indep_le_of_isNeighborhoodPacking` | proved | A neighborhood packing of G gives a bound for the k-th Betti number of I(G) by a sum of products of binomial coefficients. |
| Theorem 5.1 (Merris) | `TopComb.AdditiveCompound.sum_eigenvalues₀_le` | proved | A bound for the sum of the k largest eigenvalues of a Hermitian matrix. |
| Proposition 5.2, Laplacian matrix | `TopComb.AdditiveCompound.sum_largest_eigenvalues_lapMatrix_le` | proved | A bound for the sum of the k largest eigenvalues of the Laplacian matrix of a graph by the number of edges that meet a set of k vertices. |
| Proposition 5.2, adjacency matrix | `TopComb.AdditiveCompound.sum_largest_eigenvalues_adjMatrix_le` | proved | The sum of the k largest eigenvalues of the adjacency matrix is at most the largest number of edges with exactly one vertex in a set of k vertices. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Laplacian.card_sub_le_nthSmallest_indep` | [Lean file](../../lib/TopComb/Laplacian/IndependenceSpectrum.lean) | [Audit](../../lib/Audit/IndependenceSpectrum.lean) |
| `TopComb.Laplacian.card_div_le_homologicalConnectivity_indep` | [Lean file](../../lib/TopComb/Laplacian/IndependenceSpectrumHomology.lean) | [Audit](../../lib/Audit/IndependenceSpectrum.lean) |
| `TopComb.Laplacian.nthSmallest_vertexLaplacian_indep` | [Lean file](../../lib/TopComb/Laplacian/IndependenceSpectrum.lean) | [Audit](../../lib/Audit/IndependenceSpectrum.lean) |
| `TopComb.Laplacian.increasingEigenvalues_laplacian_indep` | [Lean file](../../lib/TopComb/Laplacian/IndependenceSpectrum.lean) | [Audit](../../lib/Audit/IndependenceSpectrum.lean) |
| `TopComb.Laplacian.finrank_redHom_indep_le` | [Lean file](../../lib/TopComb/Laplacian/IndependenceSpectrumHomology.lean) | [Audit](../../lib/Audit/IndependenceSpectrum.lean) |
| `TopComb.Laplacian.iInf_le_homologicalConnectivity_indep` | [Lean file](../../lib/TopComb/Laplacian/IndependenceSpectrumHomology.lean) | [Audit](../../lib/Audit/IndependenceSpectrum.lean) |
| `TopComb.Laplacian.fractionalQuadraticPackingNumber_le_homologicalConnectivity` | [Lean file](../../lib/TopComb/Laplacian/QuadraticPacking.lean) | [Audit](../../lib/Audit/IndependenceSpectrum.lean) |
| `TopComb.Laplacian.finrank_redHom_indep_le_of_isVectorRepresentation` | [Lean file](../../lib/TopComb/Laplacian/VectorRepresentation.lean) | [Audit](../../lib/Audit/IndependenceSpectrum.lean) |
| `TopComb.AdditiveCompound.charpoly_additiveCompound` | [Lean file](../../lib/TopComb/LinearAlgebra/AdditiveCompoundSpectrum.lean) | [Audit](../../lib/Audit/IndependenceSpectrum.lean) |
| `TopComb.AdditiveCompound.toMatrix_lieMap` | [Lean file](../../lib/TopComb/LinearAlgebra/AdditiveCompound.lean) | [Audit](../../lib/Audit/IndependenceSpectrum.lean) |
| `TopComb.Laplacian.nthSmallest_vertexLaplacian_cliqueFaces` | [Lean file](../../lib/TopComb/Laplacian/IndependenceSpectrum.lean) | [Audit](../../lib/Audit/IndependenceSpectrum.lean) |
| `TopComb.Laplacian.finrank_redHom_indep_le_of_isNeighborhoodPacking` | [Lean file](../../lib/TopComb/Laplacian/NeighborhoodPacking.lean) | [Audit](../../lib/Audit/IndependenceSpectrum.lean) |
| `TopComb.AdditiveCompound.sum_eigenvalues₀_le` | [Lean file](../../lib/TopComb/LinearAlgebra/AdditiveCompoundEigenvalues.lean) | [Audit](../../lib/Audit/IndependenceSpectrum.lean) |
| `TopComb.AdditiveCompound.sum_largest_eigenvalues_lapMatrix_le` | [Lean file](../../lib/TopComb/LinearAlgebra/AdditiveCompoundGraph.lean) | [Audit](../../lib/Audit/IndependenceSpectrum.lean) |
| `TopComb.AdditiveCompound.sum_largest_eigenvalues_adjMatrix_le` | [Lean file](../../lib/TopComb/LinearAlgebra/AdditiveCompoundGraph.lean) | [Audit](../../lib/Audit/IndependenceSpectrum.lean) |

## Differences from the paper

Theorem 1.1 is stated for the degrees k in which I(G) has a face.

In Corollary 1.5 the graph has at least one vertex, and the minimum of the empty set is infinite.
The homological connectivity is an extended natural number, so graphs with isolated vertices are
included.

The vectors in Theorem 1.7 lie in an arbitrary real inner product space.


## Not formalized

- The examples of matchings and cycles, and the remarks on other domination parameters.

## Sources consulted

- arXiv:2307.14496v2 (full text)
