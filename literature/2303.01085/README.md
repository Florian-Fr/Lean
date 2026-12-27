# Many partitions of mass assignments

Pavle V. M. Blagojević, Michael C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30
(2025), no. 1, 41–104.

Source: arXiv:2303.01085 — https://arxiv.org/abs/2303.01085

Formalized in this collection; the authors of the paper were not involved.

Continuous functions on the sphere bundle of a vector bundle are to be divided into equal parts by k
linear hyperplanes in one fibre. A condition on Stiefel–Whitney classes is sufficient. Consequences
are results for mass assignments on Grassmannians and flag manifolds, for pairwise orthogonal
hyperplanes, for zero sets of polynomials, and for spherical wedges. All numbered results of Section
2 and of Section 9.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.1 | `TopComb.MassAssignments.exists_hyperplanes_self` | proved | If e_k^j is not in the ideal of the relations of E in the variables x_1, …, x_k, then some fibre has k hyperplanes whose 2^k orthants have equal integrals for each of j functions. |
| Theorem 2.2 | `TopComb.MassAssignments.exists_hyperplanes_of_notMem` | proved | The same with normals in given subbundles E(1), …, E(k). |
| Corollary 2.3 | `TopComb.MassAssignments.exists_hyperplane_of_lt_rank` | proved | One hyperplane divides j functions equally if j is less than the rank of the bundle. |
| Proposition 2.4 | `TopComb.MassAssignments.isGreatest_one_iff` | proved | The number for one hyperplane is the largest j with a nonzero dual class in degree j - n + 1. |
| Corollary 2.5 | `TopComb.MassAssignments.bundleIota_universal` | proved | For the tautological bundle over the Grassmannian of a space of dimension d this number is d - 1. |
| Corollary 2.6 | `TopComb.MassAssignments.exists_subspace_containing` | proved | The spherical form of a theorem of Axelrod-Freed and Soberón: the subspace can be chosen to contain a given subspace. |
| Proposition 2.7 | `TopComb.MassAssignments.bundleIota_eq_iota` | proved | The number for k bundles is computed from the numbers for one hyperplane, if a product of dual classes is not zero. |
| Corollary 2.8 | `TopComb.MassAssignments.bundleIota_tautological` | proved | For the tautological bundle of l-dimensional subspaces of a space of dimension d, k ≤ l ≤ d, the number is ι_k(d, …, d). |
| Corollary 2.9 | `TopComb.MassAssignments.exists_subspace_hyperplanes` | proved | Some l-dimensional subspace has k hyperplanes that divide j ≤ 2^t + r functions equally, for r < 2^t and d ≥ 2^(t+k-1) + r + 1. |
| Corollary 2.10 | `TopComb.MassAssignments.bundleIota_flag` | proved | The number for the tautological bundles over a flag manifold is ι_k(d, …, d). |
| Corollary 2.11 | `TopComb.MassAssignments.exists_flag_hyperplanes_of_strictMono` | proved | The normals of the hyperplanes lie in the members of a flag. The bound for d is the one of Corollary 2.9. |
| Theorem 2.12 | `TopComb.MassAssignments.fairy_bread_sandwich` | proved | The Fairy Bread Sandwich theorem of Axelrod-Freed and Soberón in its spherical form. |
| Proposition 2.13 (1) | `TopComb.MassAssignments.le_iota_snoc` | proved | One more variable: a lower bound with the factor 2^k. |
| Proposition 2.13 (2) | `TopComb.MassAssignments.le_iota_of_two_pow_mul_lt` | proved | ι_k ≥ c if m_i ≥ 2^(i-1) c + 1 for all i. |
| Proposition 2.13 (3) | `TopComb.MassAssignments.iota_two_pow_mul_add_one` | proved | ι_k(c + 1, 2c + 1, …, 2^(k-1) c + 1) = c. |
| Proposition 2.13 (4) | `TopComb.MassAssignments.le_iota_append` | proved | A lower bound for two families of variables. |
| Proposition 2.13 (5) | `TopComb.MassAssignments.le_iota_snoc_of_two_mul_le` | proved | One more variable, if ι_k ≥ 2c. |
| Proposition 2.13 (6) | `TopComb.MassAssignments.le_iota_two_iff` | proved | A criterion with binomial coefficients for k = 2. |
| Proposition 2.13 (7) | `TopComb.MassAssignments.le_iota_two_two_pow_add` | proved | A lower bound for a family of pairs, k = 2. |
| Proposition 2.14 (1) | `TopComb.MassAssignments.two_pow_add_le_iota_snoc` | proved | One more variable, for numbers 2^t + r. |
| Proposition 2.14 (2) | `TopComb.MassAssignments.two_pow_add_le_iota_snoc'` | proved | The same bound under another condition on the new number. |
| Proposition 2.14 (3) | `TopComb.MassAssignments.two_pow_add_le_iota` | proved | ι_k ≥ 2^t + r if m_i ≥ 2^(t+k-1) + r + 1 for all i and r < 2^t. |
| Proposition 2.14 (4) | `TopComb.MassAssignments.two_mul_le_iota_two_mul` | proved | Doubling of all m_i. |
| Theorem 2.15 (1) | `TopComb.MassAssignments.orthIdeal_eq_orthIdeal'` | proved | Two sets of relations for orthogonal lines generate the same ideal. |
| Theorem 2.15 (2) | `TopComb.MassAssignments.exists_orthogonal_hyperplanes_self` | proved | A sufficient condition for equal parts by pairwise orthogonal hyperplanes. |
| Proposition 2.16 | `TopComb.MassAssignments.eulerForm_pow_notMem_bundleOrthIdeal` | proved | Orthogonal hyperplanes for j functions from hyperplanes for j + 1 functions in one more dimension. |
| Corollary 2.17 | `TopComb.MassAssignments.exists_orthonormal_sphere` | proved | The case of the unit sphere of one Euclidean space. |
| Corollary 2.18 | `TopComb.MassAssignments.iota_sub_one_le_omega` | proved | ω_k(n) ≥ ι_k(n+1, …, n+1) - 1. |
| Theorem 9.1 | `TopComb.MassAssignments.exists_polynomial_regionIntegral_eq_of_notMem` | proved | Equal parts by the zero sets of k homogeneous polynomials. |
| Theorem 9.3 | `TopComb.MassAssignments.exists_polynomial_measure_le_of_notMem` | proved | For continuous families of finite measures every part has at most 2^(-k) of each measure. Statement 9.2 is the contraposition. |
| Corollary 9.4 | `TopComb.MassAssignments.exists_mvPolynomial_component_lt` | proved | For j probability measures on the sphere there is a homogeneous polynomial of degree d such that every component of the complement of its zero set has measure less than C_n j / d^(n-1), with the constant of the paper. |
| Theorem 9.5 | `TopComb.MassAssignments.exists_caps_of_notMem` | proved | Equal parts by affine hyperplanes, that is, by caps. |
| Theorem 9.6 | `TopComb.MassAssignments.exists_wedges_of_notMem` | proved | Equal parts by spherical wedges in given subbundles. |
| Corollary 9.7 and Remark 9.8 | `TopComb.MassAssignments.exists_wedges` | proved | k wedges with prescribed subspaces, for j ≤ ι_k(n+1, …, n+1) integrable functions on the sphere. |
| Corollary 9.9 | `TopComb.MassAssignments.exists_wedge` | proved | One wedge for at most n functions. |
| Corollary 9.10 | `TopComb.MassAssignments.exists_parallel_hyperplanes_of_continuous` | proved | Two parallel hyperplanes with half of the integral of each of n functions on a space of dimension n - 1 between them. The theorem of Soberón and Takahashi for measures is exists_slab_measure_eq. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MassAssignments.exists_hyperplanes_self` | [Lean file](../../lib/TopComb/MassAssignments/Hyperplanes.lean) | [Audit](../../lib/Audit/MassAssignmentsMain.lean) |
| `TopComb.MassAssignments.exists_hyperplanes_of_notMem` | [Lean file](../../lib/TopComb/MassAssignments/Hyperplanes.lean) | [Audit](../../lib/Audit/MassAssignmentsMain.lean) |
| `TopComb.MassAssignments.exists_hyperplane_of_lt_rank` | [Lean file](../../lib/TopComb/MassAssignments/Hyperplanes.lean) | [Audit](../../lib/Audit/MassAssignmentsMain.lean) |
| `TopComb.MassAssignments.isGreatest_one_iff` | [Lean file](../../lib/TopComb/MassAssignments/OneHyperplane.lean) | [Audit](../../lib/Audit/MassAssignmentsMain.lean) |
| `TopComb.MassAssignments.bundleIota_universal` | [Lean file](../../lib/TopComb/MassAssignments/OneHyperplane.lean) | [Audit](../../lib/Audit/MassAssignmentsMain.lean) |
| `TopComb.MassAssignments.exists_subspace_containing` | [Lean file](../../lib/TopComb/MassAssignments/Hyperplanes.lean) | [Audit](../../lib/Audit/MassAssignmentsMain.lean) |
| `TopComb.MassAssignments.bundleIota_eq_iota` | [Lean file](../../lib/TopComb/MassAssignments/TautologicalNumbers.lean) | [Audit](../../lib/Audit/MassAssignmentsTautological.lean) |
| `TopComb.MassAssignments.bundleIota_tautological` | [Lean file](../../lib/TopComb/MassAssignments/TautologicalNumbers.lean) | [Audit](../../lib/Audit/MassAssignmentsTautological.lean) |
| `TopComb.MassAssignments.exists_subspace_hyperplanes` | [Lean file](../../lib/TopComb/MassAssignments/TautologicalPartitions.lean) | [Audit](../../lib/Audit/MassAssignmentsTautological.lean) |
| `TopComb.MassAssignments.bundleIota_flag` | [Lean file](../../lib/TopComb/MassAssignments/FlagNumbers.lean) | [Audit](../../lib/Audit/MassAssignmentsFlags.lean) |
| `TopComb.MassAssignments.exists_flag_hyperplanes_of_strictMono` | [Lean file](../../lib/TopComb/MassAssignments/FlagPartitions.lean) | [Audit](../../lib/Audit/MassAssignmentsFlags.lean) |
| `TopComb.MassAssignments.fairy_bread_sandwich` | [Lean file](../../lib/TopComb/MassAssignments/FlagFairyBread.lean) | [Audit](../../lib/Audit/MassAssignmentsFlags.lean) |
| `TopComb.MassAssignments.le_iota_snoc` | [Lean file](../../lib/TopComb/MassAssignments/IotaNumbers.lean) | [Audit](../../lib/Audit/MassAssignmentsNumbers.lean) |
| `TopComb.MassAssignments.le_iota_of_two_pow_mul_lt` | [Lean file](../../lib/TopComb/MassAssignments/IotaNumbers.lean) | [Audit](../../lib/Audit/MassAssignmentsNumbers.lean) |
| `TopComb.MassAssignments.iota_two_pow_mul_add_one` | [Lean file](../../lib/TopComb/MassAssignments/IotaNumbers.lean) | [Audit](../../lib/Audit/MassAssignmentsNumbers.lean) |
| `TopComb.MassAssignments.le_iota_append` | [Lean file](../../lib/TopComb/MassAssignments/IotaNumbers.lean) | [Audit](../../lib/Audit/MassAssignmentsNumbers.lean) |
| `TopComb.MassAssignments.le_iota_snoc_of_two_mul_le` | [Lean file](../../lib/TopComb/MassAssignments/IotaNumbers.lean) | [Audit](../../lib/Audit/MassAssignmentsNumbers.lean) |
| `TopComb.MassAssignments.le_iota_two_iff` | [Lean file](../../lib/TopComb/MassAssignments/IotaNumbers.lean) | [Audit](../../lib/Audit/MassAssignmentsNumbers.lean) |
| `TopComb.MassAssignments.le_iota_two_two_pow_add` | [Lean file](../../lib/TopComb/MassAssignments/IotaNumbers.lean) | [Audit](../../lib/Audit/MassAssignmentsNumbers.lean) |
| `TopComb.MassAssignments.two_pow_add_le_iota_snoc` | [Lean file](../../lib/TopComb/MassAssignments/IotaNumbers.lean) | [Audit](../../lib/Audit/MassAssignmentsNumbers.lean) |
| `TopComb.MassAssignments.two_pow_add_le_iota_snoc'` | [Lean file](../../lib/TopComb/MassAssignments/IotaNumbers.lean) | [Audit](../../lib/Audit/MassAssignmentsNumbers.lean) |
| `TopComb.MassAssignments.two_pow_add_le_iota` | [Lean file](../../lib/TopComb/MassAssignments/IotaNumbers.lean) | [Audit](../../lib/Audit/MassAssignmentsNumbers.lean) |
| `TopComb.MassAssignments.two_mul_le_iota_two_mul` | [Lean file](../../lib/TopComb/MassAssignments/IotaNumbers.lean) | [Audit](../../lib/Audit/MassAssignmentsNumbers.lean) |
| `TopComb.MassAssignments.orthIdeal_eq_orthIdeal'` | [Lean file](../../lib/TopComb/MassAssignments/OrthogonalIdeal.lean) | [Audit](../../lib/Audit/MassAssignmentsOrthogonal.lean) |
| `TopComb.MassAssignments.exists_orthogonal_hyperplanes_self` | [Lean file](../../lib/TopComb/MassAssignments/OrthogonalPartitions.lean) | [Audit](../../lib/Audit/MassAssignmentsOrthogonal.lean) |
| `TopComb.MassAssignments.eulerForm_pow_notMem_bundleOrthIdeal` | [Lean file](../../lib/TopComb/MassAssignments/OrthogonalPartitions.lean) | [Audit](../../lib/Audit/MassAssignmentsOrthogonal.lean) |
| `TopComb.MassAssignments.exists_orthonormal_sphere` | [Lean file](../../lib/TopComb/MassAssignments/OrthogonalPartitions.lean) | [Audit](../../lib/Audit/MassAssignmentsOrthogonal.lean) |
| `TopComb.MassAssignments.iota_sub_one_le_omega` | [Lean file](../../lib/TopComb/MassAssignments/OrthogonalNumbers.lean) | [Audit](../../lib/Audit/MassAssignmentsOrthogonal.lean) |
| `TopComb.MassAssignments.exists_polynomial_regionIntegral_eq_of_notMem` | [Lean file](../../lib/TopComb/MassAssignments/PolynomialPartitions.lean) | [Audit](../../lib/Audit/MassAssignmentsPolynomials.lean) |
| `TopComb.MassAssignments.exists_polynomial_measure_le_of_notMem` | [Lean file](../../lib/TopComb/MassAssignments/PolynomialPartitions.lean) | [Audit](../../lib/Audit/MassAssignmentsPolynomials.lean) |
| `TopComb.MassAssignments.exists_mvPolynomial_component_lt` | [Lean file](../../lib/TopComb/MassAssignments/PolynomialComponents.lean) | [Audit](../../lib/Audit/MassAssignmentsPolynomials.lean) |
| `TopComb.MassAssignments.exists_caps_of_notMem` | [Lean file](../../lib/TopComb/MassAssignments/WedgeBundles.lean) | [Audit](../../lib/Audit/MassAssignmentsAffine.lean) |
| `TopComb.MassAssignments.exists_wedges_of_notMem` | [Lean file](../../lib/TopComb/MassAssignments/WedgeBundles.lean) | [Audit](../../lib/Audit/MassAssignmentsAffine.lean) |
| `TopComb.MassAssignments.exists_wedges` | [Lean file](../../lib/TopComb/MassAssignments/WedgeSubspaces.lean) | [Audit](../../lib/Audit/MassAssignmentsAffine.lean) |
| `TopComb.MassAssignments.exists_wedge` | [Lean file](../../lib/TopComb/MassAssignments/WedgeSubspaces.lean) | [Audit](../../lib/Audit/MassAssignmentsAffine.lean) |
| `TopComb.MassAssignments.exists_parallel_hyperplanes_of_continuous` | [Lean file](../../lib/TopComb/MassAssignments/AffineSlabs.lean) | [Audit](../../lib/Audit/MassAssignmentsAffine.lean) |

## Differences from the paper

A vector bundle is a continuous family of orthogonal projections of a Euclidean space.

The base space is any topological space, in place of a compact connected ENR; it is nonempty where
only the numbers ι_k or ω_k are used.

The parts of the sphere are given by the 2^k choices of signs. Some of them may be empty.

Typo in Corollaries 2.9 and 2.11: the bound should read d ≥ 2^(t+k-1) + r + 1.

The nonvanishing of the power of the dual class in 2.8 is proved by induction over projective
bundles, without the formula of Giambelli.

ω_k(2^(t+k-1)) = 2^t - 1 is proved (omega_two_pow). Typos in the table before Corollary 2.18:
ω_2(8), ω_3(8) and ω_4(8) should read 3, 1 and 0.


## Not formalized

- The computer-calculated table of values of ω_k(n) before Corollary 2.18, except for the values at
  powers of two.
- Section 10 on real flag manifolds.

## Sources consulted

- arXiv:2303.01085v2 (full text)
