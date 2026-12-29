# Topological Tverberg Theorems for Products of Polytopes

Steven Simon, *Topological Tverberg Theorems for Products of Polytopes*, preprint (2026).

Source: arXiv:2608.02979 — https://arxiv.org/abs/2608.02979

Formalized in this collection; the authors of the paper were not involved.

A Tverberg-type theorem for products of polytopes: for a continuous map to Euclidean space one finds
pairwise disjoint faces in each factor such that the images of all products of these faces have a
common point. The numbers of faces are powers of a prime number. The total dimension is smaller than
in the topological Tverberg theorem for one polytope. There are consequences for point sets indexed
by grids and versions with bounds on the dimensions of the faces. Theorems 1.3, 1.4, 1.8 and 5.2,
Corollary 1.2, parts (a), (c) and (d) of Theorem 1.5, and Corollary 1.6 and Theorem 1.9 for all
dimensions that come from these results. Part (b) of Theorem 1.5 is proved for symmetric maps and d
= 2^s with s ≥ 2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Corollary 1.2 | `TopComb.PolytopeTverberg.exists_disjoint_faces_of_isPrimePow` | proved | For a prime power r, a continuous map from a polytope of dimension at least (r − 1)(d + 1) to ℝ^d has r pairwise disjoint faces whose images have a common point. |
| Theorem 1.3, p = 2 | `TopComb.SimonProductTverberg.admissible_grouped_geometric` | proved | The theorem for p = 2, for every division of the ℓ indices into blocks and every target dimension. |
| Theorem 1.3, odd primes | `TopComb.SimonProductTverberg.admissible_grouped_odd_geometric_printed` | proved | The theorem for odd primes in the printed dimensions, for every division of the indices into blocks. |
| Theorem 1.4 | `TopComb.SimonProductTverberg.RecursiveWeights.admissible_grouped` | proved | The theorem for all dimensions given by the recursion, for every division of the indices into blocks. |
| Theorem 1.4, recursion | `TopComb.SimonProductTverberg.exists_recursiveWeights` | proved | The recursion gives a list of numbers for every positive target dimension. |
| Theorem 1.4, coefficient | `TopComb.SimonProductTverberg.RecursiveWeights.coeff_eq_one` | proved | The coefficient of the monomial given by the recursion is one modulo 2. |
| Theorem 1.5(a) | `TopComb.SimonProductTverberg.admissible_two_prescribed` | proved | If d + 1 is a power of two, all pairs of dimensions at least d + 1 with sum 3d + 2 have the property for two faces in each factor. |
| Theorem 1.5(b), symmetric maps | `TopComb.SimonProductTverberg.exists_points_dihedral_symmetric` | proved-weaker | For d = 2^s with s ≥ 2 and a continuous map f with f(x, y) = f(y, x) there are two points with disjoint supports in each factor such that f agrees at all four pairs. |
| Section 6, exchange of the factors | `TopComb.SimonProductTverberg.testMap_swap_of_symmetric` | proved | For a symmetric map the test map is equivariant under the exchange of the two factors. |
| Section 6, maps that are not symmetric | `TopComb.SimonProductTverberg.exists_testMap_not_swap_equivariant` | proved | There is a continuous map whose test map does not satisfy the equation for the exchange of the two factors. |
| Theorem 1.5(c) | `TopComb.SimonProductTverberg.admissible_odd_balanced_two_printed` | proved | The theorem for an odd prime p and p faces in each of two factors of equal dimension, if the base-p digits of d(p − 1)/2 are even. |
| Theorem 1.5(d) | `TopComb.SimonProductTverberg.admissible_grouped_odd_balanced` | proved | The theorem for p^ℓ faces in each of two factors of equal dimension, if d(p − 1)/2 is twice a power of p. |
| Theorem 5.2(a) | `TopComb.SimonProductTverberg.admissible_two` | proved | The dimensions d + i + 1 and 2d − i + 1 have the property for two faces in each factor, if the binomial coefficient of d and i is odd. |
| Theorem 5.2(b) | `TopComb.SimonProductTverberg.admissible_two_odd_printed` | proved | The criterion with a binomial coefficient for odd primes and two factors. |
| Propositions 2.1 and 3.1(a) | `TopComb.SimonProductTverberg.exists_points_grouped_binary` | proved | A coefficient that is nonzero modulo 2 gives points with disjoint supports in each factor such that the map agrees at all combinations. |
| Propositions 2.1 and 3.1(b) | `TopComb.SimonProductTverberg.exists_points_grouped_odd` | proved | The same criterion for odd primes. |
| Propositions 2.1 and 3.1(a), faces | `TopComb.SimonProductTverberg.admissible_grouped_binary` | proved | The criterion for p = 2 with faces in place of points. |
| Propositions 2.1 and 3.1(b), faces | `TopComb.SimonProductTverberg.admissible_grouped_odd` | proved | The criterion for odd primes with faces in place of points. |
| Section 1.2, polytopes | `TopComb.SimonProductTverberg.exists_polytope_family` | proved | If the theorem with points holds for a product of simplices, then the theorem with faces holds for all products of polytopes of at least these dimensions. |
| Section 1.2, polytopes, p = 2 | `TopComb.SimonProductTverberg.grouped_polytope_family` | proved | The criterion for p = 2 for products of arbitrary polytopes. |
| Section 1.2, polytopes, odd primes | `TopComb.SimonProductTverberg.grouped_odd_polytope_family` | proved | The criterion for odd primes for products of arbitrary polytopes. |
| Corollary 1.6 | `TopComb.SimonProductTverberg.Admissible.tensor_partition_general` | proved | Every theorem on products of simplices gives partitions of the index sets such that all tensor hulls have a common point. |
| Corollary 1.6, p = 2 | `TopComb.SimonProductTverberg.grouped_tensor_partition` | proved | The corollary for all dimensions that satisfy the criterion for p = 2. |
| Corollary 1.6, odd primes | `TopComb.SimonProductTverberg.grouped_odd_tensor_partition` | proved | The corollary for all dimensions that satisfy the criterion for odd primes. |
| Theorem 1.8 | `TopComb.SimonProductTverberg.simplex_small_faces` | proved | For a prime power r, a continuous map from a simplex of dimension (d + 2)(r − 1) to ℝ^d has r disjoint faces with the printed bound on the dimension whose images have a common point. |
| Theorem 1.8, polytopes | `TopComb.SimonProductTverberg.polytope_small_faces` | proved | The same theorem for all polytopes of this dimension. |
| Theorem 1.9, p = 2 | `TopComb.SimonProductTverberg.BinaryCriterion.small_family` | proved | The theorem for all dimensions that satisfy the criterion for p = 2. |
| Theorem 1.9, odd primes | `TopComb.SimonProductTverberg.small_family_odd` | proved | The theorem for all dimensions that satisfy the criterion for odd primes. |
| Theorem 1.9, polytopes, p = 2 | `TopComb.SimonProductTverberg.BinaryCriterion.small_polytope_family` | proved | The theorem for products of polytopes for p = 2. |
| Theorem 1.9, polytopes, odd primes | `TopComb.SimonProductTverberg.small_polytope_family_odd` | proved | The theorem for products of polytopes for odd primes. |
| Theorem 1.9, dimensions of Theorem 1.3, p = 2 | `TopComb.SimonProductTverberg.criterion_geometric` | proved | The dimensions of Theorem 1.3 satisfy the criterion for p = 2. |
| Theorem 1.9, dimensions of Theorem 1.4 | `TopComb.SimonProductTverberg.RecursiveWeights.criterion` | proved | The dimensions of Theorem 1.4 satisfy the criterion for p = 2. |
| Theorem 1.9, dimensions of Theorem 1.5(a) | `TopComb.SimonProductTverberg.criterion_two_prescribed` | proved | The dimensions of Theorem 1.5(a) satisfy the criterion for p = 2. |
| Theorem 1.9, dimensions of Theorem 1.3, odd primes | `TopComb.SimonProductTverberg.oddEuler_pow_geometric_coeff_perm` | proved | The dimensions of Theorem 1.3 satisfy the criterion for odd primes. |
| Theorem 1.9, dimensions of Theorem 1.5(c) | `TopComb.SimonProductTverberg.oddEuler_two_balanced_coeff_nonzero` | proved | The dimensions of Theorem 1.5(c) satisfy the criterion for odd primes. |
| Theorem 1.9, dimensions of Theorem 1.5(d) | `TopComb.SimonProductTverberg.oddEuler_balanced_coeff_nonzero` | proved | The dimensions of Theorem 1.5(d) satisfy the criterion for odd primes. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PolytopeTverberg.exists_disjoint_faces_of_isPrimePow` | [Lean file](../../lib/TopComb/PolytopeTverberg/PrimePower.lean) | [Audit](../../lib/Audit/PolytopeTverberg.lean) |
| `TopComb.SimonProductTverberg.admissible_grouped_geometric` | [Lean file](../../lib/TopComb/SimonProductTverberg/Blocks.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.admissible_grouped_odd_geometric_printed` | [Lean file](../../lib/TopComb/SimonProductTverberg/OddDimensions.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.RecursiveWeights.admissible_grouped` | [Lean file](../../lib/TopComb/SimonProductTverberg/Blocks.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.exists_recursiveWeights` | [Lean file](../../lib/TopComb/SimonProductTverberg/Dimensions.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.RecursiveWeights.coeff_eq_one` | [Lean file](../../lib/TopComb/SimonProductTverberg/Dimensions.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.admissible_two_prescribed` | [Lean file](../../lib/TopComb/SimonProductTverberg/Dimensions.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.exists_points_dihedral_symmetric` | [Lean file](../../lib/TopComb/SimonProductTverberg/DihedralScope.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.testMap_swap_of_symmetric` | [Lean file](../../lib/TopComb/SimonProductTverberg/DihedralScope.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.exists_testMap_not_swap_equivariant` | [Lean file](../../lib/TopComb/SimonProductTverberg/DihedralScope.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.admissible_odd_balanced_two_printed` | [Lean file](../../lib/TopComb/SimonProductTverberg/OddDimensions.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.admissible_grouped_odd_balanced` | [Lean file](../../lib/TopComb/SimonProductTverberg/BalancedConsequences.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.admissible_two` | [Lean file](../../lib/TopComb/SimonProductTverberg/Dimensions.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.admissible_two_odd_printed` | [Lean file](../../lib/TopComb/SimonProductTverberg/OddDimensions.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.exists_points_grouped_binary` | [Lean file](../../lib/TopComb/SimonProductTverberg/Blocks.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.exists_points_grouped_odd` | [Lean file](../../lib/TopComb/SimonProductTverberg/OddConsequences.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.admissible_grouped_binary` | [Lean file](../../lib/TopComb/SimonProductTverberg/Blocks.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.admissible_grouped_odd` | [Lean file](../../lib/TopComb/SimonProductTverberg/OddConsequences.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.exists_polytope_family` | [Lean file](../../lib/TopComb/SimonProductTverberg/Polytopes.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.grouped_polytope_family` | [Lean file](../../lib/TopComb/SimonProductTverberg/GroupedConsequences.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.grouped_odd_polytope_family` | [Lean file](../../lib/TopComb/SimonProductTverberg/OddConsequences.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.Admissible.tensor_partition_general` | [Lean file](../../lib/TopComb/SimonProductTverberg/Auxiliary.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.grouped_tensor_partition` | [Lean file](../../lib/TopComb/SimonProductTverberg/GroupedConsequences.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.grouped_odd_tensor_partition` | [Lean file](../../lib/TopComb/SimonProductTverberg/OddConsequences.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.simplex_small_faces` | [Lean file](../../lib/TopComb/SimonProductTverberg/Auxiliary.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.polytope_small_faces` | [Lean file](../../lib/TopComb/SimonProductTverberg/SmallPolytopes.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.BinaryCriterion.small_family` | [Lean file](../../lib/TopComb/SimonProductTverberg/Constraints.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.small_family_odd` | [Lean file](../../lib/TopComb/SimonProductTverberg/OddSmallConsequences.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.BinaryCriterion.small_polytope_family` | [Lean file](../../lib/TopComb/SimonProductTverberg/SmallPolytopes.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.small_polytope_family_odd` | [Lean file](../../lib/TopComb/SimonProductTverberg/OddSmallConsequences.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.criterion_geometric` | [Lean file](../../lib/TopComb/SimonProductTverberg/Dimensions.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.RecursiveWeights.criterion` | [Lean file](../../lib/TopComb/SimonProductTverberg/Dimensions.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.criterion_two_prescribed` | [Lean file](../../lib/TopComb/SimonProductTverberg/Dimensions.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.oddEuler_pow_geometric_coeff_perm` | [Lean file](../../lib/TopComb/SimonProductTverberg/OddCoefficients.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.oddEuler_two_balanced_coeff_nonzero` | [Lean file](../../lib/TopComb/SimonProductTverberg/OddTwoCoefficients.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |
| `TopComb.SimonProductTverberg.oddEuler_balanced_coeff_nonzero` | [Lean file](../../lib/TopComb/SimonProductTverberg/OddBalancedCoefficients.lean) | [Audit](../../lib/Audit/SimonProductTverberg.lean) |

## Differences from the paper

The theorems for p = 2 and for odd primes are separate theorems.

The formal criteria give points: in each factor there are points with pairwise disjoint supports
such that the map agrees at all combinations. The faces are the supports. This is what the proof in
the paper gives as well, and the step to general polytopes uses it.

The formal criteria are stated for the representations in the main theorems. Proposition 3.1 of the
paper is stated for all representations of the group.

For p = 2 a product of spheres is mapped to the product of the deleted products. For odd primes
products of joins of cyclic groups take this role. The paper uses skeleta of classifying spaces.

The coefficient in Theorem 1.5(d) is computed with the square of a Moore determinant.

The proof of Theorem 1.5(b) in Section 6 uses a test map that is equivariant under the exchange of
the two factors. This equation holds for symmetric maps f. The formal theorem has the condition f(x,
y) = f(y, x).

Theorem 1.5(d) is stated for all odd primes with d(p − 1)/2 = 2p^s. This equation leaves only p = 3
and p = 5.


## Not formalized

- Theorem 1.5(b) for maps that are not symmetric, and for d = 2.
- Corollary 1.6 and Theorem 1.9 for the dimensions of Theorem 1.5(b), and Remark 6.3 on d = 2^s + 1.
- Proposition 3.1 for arbitrary representations, and Proposition 6.1.
- Lemma 5.1, and the remarks on lower bounds for the dimensions in Section 1.2 and Remark 2.2.
- Corollary 1.6 and Theorem 1.9 have no separate formal statement for each family of dimensions.
  They follow from the general statements and the criteria in the list.

## Sources consulted

- arXiv:2608.02979v2 (full text)
