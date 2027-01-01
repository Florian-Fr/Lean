# Effective Resistance in Simplicial Complexes: Generalizations and Properties

Inés García-Redondo, Claudia Landi, Sarah Percival, Anda Skeja, Bei Wang, Ling Zhou, *Effective
Resistance in Simplicial Complexes: Generalizations and Properties*, preprint (2025).

Source: arXiv:2511.10749 — https://arxiv.org/abs/2511.10749

Formalized in this collection; the authors of the paper were not involved.

The effective resistance between two vertices of an electrical network measures how strongly the
network connects them. The paper extends this notion from edges of graphs to all chains of a
weighted simplicial complex and studies which classical results carry over. The formal part contains
the resistance operator as an orthogonal projection, the principle of Thomson on minimal power, the
theorem of Foster on the sum of all resistances, the metrics defined by the effective resistance,
and the weighted matrix-tree theorem with the probability that a simplex lies in a random spanning
tree. Proposition 6.9, Corollary 6.10, Theorem 7.2, Theorems 8.1 and 8.9, Theorem 9.2, Corollary
9.4, Theorems 10.23 and 10.26 and Corollary 10.28, for weighted chains and, in Sections 6 to 9, for
linear maps between Euclidean spaces.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Section 2.1 | `TopComb.SimplicialResistance.isMoorePenrose_pseudoInverse` | proved | The constructed pseudoinverse of a linear map satisfies the four Moore–Penrose equations. |
| Section 2.1, uniqueness | `TopComb.SimplicialResistance.IsMoorePenrose.unique` | proved | A map that satisfies the four Moore–Penrose equations is the pseudoinverse. |
| Definition 2.7 | `TopComb.SimplicialResistance.normalize_simplex` | proved | The simplices multiplied by the square roots of their weights are the orthonormal basis used for the chains. |
| Section 2.2, boundary | `TopComb.SimplicialResistance.boundary_simplex` | proved | The boundary of a simplex is the alternating sum of its facets. |
| Equation (25) | `TopComb.SimplicialResistance.solves_iff` | proved | A current satisfies the circuit laws for a prescribed boundary if and only if it has this boundary and lies in the image of the adjoint boundary map. |
| Equation (34) | `TopComb.SimplicialResistance.resistanceOperator_eq_comp` | proved | The two expressions for the resistance operator agree. |
| Proposition 6.9 | `TopComb.SimplicialResistance.resistanceOperator_eq_projection` | proved | The resistance operator is the orthogonal projection onto the image of the adjoint boundary map. |
| Corollary 6.10 | `TopComb.SimplicialResistance.resistance_eq_norm_sq` | proved | The effective resistance of a chain is the squared norm of its image under the resistance operator. |
| Corollary 6.10, symmetry | `TopComb.SimplicialResistance.form_comm` | proved | The bilinear form of the effective resistance is symmetric. |
| Remark 6.8(2) | `TopComb.SimplicialResistance.resistance_normalized` | proved | The resistance of a normalized simplex is the weight of the simplex times the resistance of the simplex. |
| Theorem 7.2 | `TopComb.SimplicialResistance.thomson_chains` | proved | A current that satisfies the circuit laws has the least power among all chains with the same boundary, and this power equals its effective resistance. |
| Theorem 7.2, linear maps | `TopComb.SimplicialResistance.thomson` | proved | The same statement holds for every linear map between Euclidean spaces. |
| Theorem 9.2, equation (46) | `TopComb.SimplicialResistance.foster_eigenvalues_chains` | proved | The eigenvalues of the resistance operator, with multiplicities, add up to the rank of the adjoint boundary map, which is the number of faces in the lower dimension minus the dimension of its kernel. |
| Theorem 9.2, equation (47) | `TopComb.SimplicialResistance.foster_basis_chains` | proved | The effective resistances of the elements of any orthonormal basis of the chains add up to the same rank. |
| Corollary 9.4 | `TopComb.SimplicialResistance.foster_matrix` | proved | The sum of weight times effective resistance over all simplices of one dimension is the rank of the transposed boundary matrix. |
| Equation (36) | `TopComb.SimplicialResistance.chainDist_eq_sqrt` | proved | The distance between two chains is the norm of the image of their difference under the resistance operator, the square root of the effective resistance of the difference. |
| Theorem 8.1(1) | `TopComb.SimplicialResistance.chainDist_pseudo` | proved | This distance is a pseudometric on the chains. |
| Theorem 8.1(1), metric | `TopComb.SimplicialResistance.chainDist_metric_iff` | proved | It is a metric if and only if the boundary map is injective. |
| Equations (37) and (38) | `TopComb.SimplicialResistance.boundaryDist_sq` | proved | On a coset of the boundaries the finite branch of the extended distance is the square root of the effective resistance on boundaries. |
| Equation (37) | `TopComb.SimplicialResistance.extendedDist_of_boundary` | proved | For two chains whose difference is a boundary, the extended distance is the norm of the resistance operator in the next dimension applied to any preimage. |
| Theorem 8.1(2) | `TopComb.SimplicialResistance.boundaryDist_metric` | proved | For every chain, the distance on boundaries is a metric on its coset of the image of the next boundary map. |
| Theorem 8.1, chains | `TopComb.SimplicialResistance.metrics_chains` | proved | Both statements for the weighted boundary maps of a finite simplicial complex. |
| Theorem 8.9 | `TopComb.SimplicialResistance.squared_metric` | proved | If b₁, …, b_m are linearly independent boundaries whose Gram matrix A of the effective resistance on boundaries satisfies (A⁻¹)ᵢⱼ ≤ 0 for i ≠ j and nonnegative row sums of A⁻¹, then the effective resistance on boundaries, the square of the distance, is a metric on {α₀, α₀ + b₁, …, α₀ + b_m}, for every chain α₀. |
| Theorem 8.9, chains | `TopComb.SimplicialResistance.squared_metric_chains` | proved | The same statement for the weighted boundary maps of a finite simplicial complex. |
| Theorem 8.9, minimum principle | `TopComb.SimplicialResistance.RowConditions.lower_bound` | proved | A discrete minimum principle for matrices with these sign conditions, from which the needed angles of the triangle inequality follow. |
| Definition 10.10 | `TopComb.SimplicialResistance.weightedTrees_pos` | proved | If the reduced integral homology in degree d − 1 is finite, a simplicial spanning tree exists, and the weighted tree number, the sum over all spanning trees of the squared order of their homology in degree d − 1 times the product of the weights, is positive. |
| Theorem 10.23, principal minors | `TopComb.SimplicialResistance.Root.sum_reduced` | proved | The sum of the principal minors of the up-Laplacian that omit the rows of a spanning tree in the lower dimension. |
| Theorem 10.23, coefficients | `TopComb.SimplicialResistance.Root.coeff_tree` | proved | The contribution of the omitted rows of a lower tree is the product of the weights of its faces. |
| Theorem 10.23 | `TopComb.SimplicialResistance.weighted_matrix_tree` | proved | For d ≥ 1, if the reduced integral homology is finite in degrees d − 1 and d − 2, the pseudo-determinant of the weighted up-Laplacian in degree d − 1 is τ_d τ_{d−1} divided by \|H̃_{d−2}(K; ℤ)\|² and the product of the weights of the (d − 1)-faces. |
| Theorem 10.26, kernel | `TopComb.SimplicialResistance.Root.ker_cutBoundary` | proved | Omitting the rows of a lower tree preserves the kernel of the boundary map. |
| Theorem 10.26, resistance | `TopComb.SimplicialResistance.Root.reduced_resistance` | proved | The effective resistance of a d-simplex is read off from the reduced Laplacian by the matrix determinant lemma. |
| Theorem 10.26 | `TopComb.SimplicialResistance.tree_ratio` | proved | The weighted tree number restricted to the trees that contain a d-simplex σ, divided by the weighted tree number, is w(σ) r_σ. |
| Corollary 10.28 | `TopComb.SimplicialResistance.tree_distribution` | proved | Normalized weighted tree numbers form a probability distribution on the simplicial spanning trees. |
| Corollary 10.28, inclusion | `TopComb.SimplicialResistance.inclusion_probability` | proved | Under this distribution a d-simplex σ lies in the random spanning tree with probability w(σ) r_σ. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.SimplicialResistance.isMoorePenrose_pseudoInverse` | [Lean file](../../lib/TopComb/SimplicialResistance/Pseudoinverse.lean) | [Audit](../../lib/Audit/SimplicialResistance.lean) |
| `TopComb.SimplicialResistance.IsMoorePenrose.unique` | [Lean file](../../lib/TopComb/SimplicialResistance/Pseudoinverse.lean) | [Audit](../../lib/Audit/SimplicialResistance.lean) |
| `TopComb.SimplicialResistance.normalize_simplex` | [Lean file](../../lib/TopComb/SimplicialResistance/Chains.lean) | [Audit](../../lib/Audit/SimplicialResistance.lean) |
| `TopComb.SimplicialResistance.boundary_simplex` | [Lean file](../../lib/TopComb/SimplicialResistance/Chains.lean) | [Audit](../../lib/Audit/SimplicialResistance.lean) |
| `TopComb.SimplicialResistance.solves_iff` | [Lean file](../../lib/TopComb/SimplicialResistance/Principles.lean) | [Audit](../../lib/Audit/SimplicialResistance.lean) |
| `TopComb.SimplicialResistance.resistanceOperator_eq_comp` | [Lean file](../../lib/TopComb/SimplicialResistance/Operator.lean) | [Audit](../../lib/Audit/SimplicialResistance.lean) |
| `TopComb.SimplicialResistance.resistanceOperator_eq_projection` | [Lean file](../../lib/TopComb/SimplicialResistance/Operator.lean) | [Audit](../../lib/Audit/SimplicialResistance.lean) |
| `TopComb.SimplicialResistance.resistance_eq_norm_sq` | [Lean file](../../lib/TopComb/SimplicialResistance/Operator.lean) | [Audit](../../lib/Audit/SimplicialResistance.lean) |
| `TopComb.SimplicialResistance.form_comm` | [Lean file](../../lib/TopComb/SimplicialResistance/Operator.lean) | [Audit](../../lib/Audit/SimplicialResistance.lean) |
| `TopComb.SimplicialResistance.resistance_normalized` | [Lean file](../../lib/TopComb/SimplicialResistance/Simplices.lean) | [Audit](../../lib/Audit/SimplicialResistance.lean) |
| `TopComb.SimplicialResistance.thomson_chains` | [Lean file](../../lib/TopComb/SimplicialResistance/Simplices.lean) | [Audit](../../lib/Audit/SimplicialResistance.lean) |
| `TopComb.SimplicialResistance.thomson` | [Lean file](../../lib/TopComb/SimplicialResistance/Principles.lean) | [Audit](../../lib/Audit/SimplicialResistance.lean) |
| `TopComb.SimplicialResistance.foster_eigenvalues_chains` | [Lean file](../../lib/TopComb/SimplicialResistance/Simplices.lean) | [Audit](../../lib/Audit/SimplicialResistance.lean) |
| `TopComb.SimplicialResistance.foster_basis_chains` | [Lean file](../../lib/TopComb/SimplicialResistance/Simplices.lean) | [Audit](../../lib/Audit/SimplicialResistance.lean) |
| `TopComb.SimplicialResistance.foster_matrix` | [Lean file](../../lib/TopComb/SimplicialResistance/Simplices.lean) | [Audit](../../lib/Audit/SimplicialResistance.lean) |
| `TopComb.SimplicialResistance.chainDist_eq_sqrt` | [Lean file](../../lib/TopComb/SimplicialResistance/Metrics.lean) | [Audit](../../lib/Audit/ResistanceCompletion.lean) |
| `TopComb.SimplicialResistance.chainDist_pseudo` | [Lean file](../../lib/TopComb/SimplicialResistance/Metrics.lean) | [Audit](../../lib/Audit/ResistanceCompletion.lean) |
| `TopComb.SimplicialResistance.chainDist_metric_iff` | [Lean file](../../lib/TopComb/SimplicialResistance/Metrics.lean) | [Audit](../../lib/Audit/ResistanceCompletion.lean) |
| `TopComb.SimplicialResistance.boundaryDist_sq` | [Lean file](../../lib/TopComb/SimplicialResistance/Metrics.lean) | [Audit](../../lib/Audit/ResistanceCompletion.lean) |
| `TopComb.SimplicialResistance.extendedDist_of_boundary` | [Lean file](../../lib/TopComb/SimplicialResistance/Metrics.lean) | [Audit](../../lib/Audit/ResistanceCompletion.lean) |
| `TopComb.SimplicialResistance.boundaryDist_metric` | [Lean file](../../lib/TopComb/SimplicialResistance/Metrics.lean) | [Audit](../../lib/Audit/ResistanceCompletion.lean) |
| `TopComb.SimplicialResistance.metrics_chains` | [Lean file](../../lib/TopComb/SimplicialResistance/Metrics.lean) | [Audit](../../lib/Audit/ResistanceCompletion.lean) |
| `TopComb.SimplicialResistance.squared_metric` | [Lean file](../../lib/TopComb/SimplicialResistance/InverseGram.lean) | [Audit](../../lib/Audit/ResistanceCompletion.lean) |
| `TopComb.SimplicialResistance.squared_metric_chains` | [Lean file](../../lib/TopComb/SimplicialResistance/InverseGram.lean) | [Audit](../../lib/Audit/ResistanceCompletion.lean) |
| `TopComb.SimplicialResistance.RowConditions.lower_bound` | [Lean file](../../lib/TopComb/SimplicialResistance/InverseGram.lean) | [Audit](../../lib/Audit/ResistanceCompletion.lean) |
| `TopComb.SimplicialResistance.weightedTrees_pos` | [Lean file](../../lib/TopComb/SimplicialResistance/TreeWeights.lean) | [Audit](../../lib/Audit/ResistanceCompletion.lean) |
| `TopComb.SimplicialResistance.Root.sum_reduced` | [Lean file](../../lib/TopComb/SimplicialResistance/TreeWeights.lean) | [Audit](../../lib/Audit/ResistanceCompletion.lean) |
| `TopComb.SimplicialResistance.Root.coeff_tree` | [Lean file](../../lib/TopComb/SimplicialResistance/WeightedMatrixTree.lean) | [Audit](../../lib/Audit/ResistanceCompletion.lean) |
| `TopComb.SimplicialResistance.weighted_matrix_tree` | [Lean file](../../lib/TopComb/SimplicialResistance/WeightedMatrixTree.lean) | [Audit](../../lib/Audit/ResistanceCompletion.lean) |
| `TopComb.SimplicialResistance.Root.ker_cutBoundary` | [Lean file](../../lib/TopComb/SimplicialResistance/ReducedResistance.lean) | [Audit](../../lib/Audit/ResistanceCompletion.lean) |
| `TopComb.SimplicialResistance.Root.reduced_resistance` | [Lean file](../../lib/TopComb/SimplicialResistance/ReducedResistance.lean) | [Audit](../../lib/Audit/ResistanceCompletion.lean) |
| `TopComb.SimplicialResistance.tree_ratio` | [Lean file](../../lib/TopComb/SimplicialResistance/TreeProbability.lean) | [Audit](../../lib/Audit/ResistanceCompletion.lean) |
| `TopComb.SimplicialResistance.tree_distribution` | [Lean file](../../lib/TopComb/SimplicialResistance/TreeProbability.lean) | [Audit](../../lib/Audit/ResistanceCompletion.lean) |
| `TopComb.SimplicialResistance.inclusion_probability` | [Lean file](../../lib/TopComb/SimplicialResistance/TreeProbability.lean) | [Audit](../../lib/Audit/ResistanceCompletion.lean) |

## Differences from the paper

The paper presents these results as extensions of known theorems on graphs. The formal proof of
Theorem 7.2 identifies the resistance with the power through the projection in Proposition 6.9 and
then compares two chains with the same boundary as in the paper.

The operator, the principle of Thomson and both forms of the theorem of Foster are proved for every
linear map between finite-dimensional real inner product spaces. The statements on simplicial chains
are special cases.

Chains are written in the orthonormal basis of weighted simplices. The boundary map is the usual one
in the basis of simplices.

For Theorem 9.2 and Corollary 9.4 in degree zero the target of the boundary map is zero, as in the
paper.

Theorems 8.1 and 8.9 are proved for every linear map between finite-dimensional real inner product
spaces; the distances on cosets of the boundaries use the finite branch of the extended distance of
the paper. The proof of Theorem 8.9 derives nonobtuse angles from a discrete minimum principle for
the inverse Gram matrix and does not use the auxiliary graph of Lemma 8.12.

In Theorems 10.23 and 10.26 the vanishing of the reduced Betti numbers in degrees d − 1 and d − 2 is
expressed as finiteness of the reduced integral homology in these degrees. A spanning tree is given
by its top faces, with the full skeleton below. The complex may have faces above dimension d, which
do not enter the identities. For d − 1 = 0 the lower tree number is the sum of the vertex weights.

The proof of Theorem 10.23 uses the determinant of the reduced Laplacian and the sum of its
principal minors, and the first nonzero coefficient of the characteristic polynomial for the
pseudo-determinant, in place of exterior powers. Theorem 10.26 is proved by doubling the weight of
one simplex and the matrix determinant lemma.


## Not formalized

- The results of Sections 2 to 4 on cochains, on the matrices of coboundary maps, and on the
  voltages and currents generated by a boundary, among them Proposition 4.2 and Corollary 4.3.
- The effective resistance on boundaries and on cochains in Section 6 beyond the forms used in
  Section 8.
- Lemma 8.6, Proposition 8.7, Corollary 8.8 and Lemma 8.12, and the examples of Section 8 on the
  square root of the resistance on boundaries.
- Proposition 10.7, Corollary 10.8 and the lemmas on pseudo-determinants and exterior powers in
  Section 10.
- The comparison with earlier definitions of effective resistance in Section 11, with Propositions
  11.6 and 11.7.

## Sources consulted

- arXiv:2511.10749v2 (full text)
