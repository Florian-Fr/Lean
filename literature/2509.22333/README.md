# Tensor rank of the determinant and periodic triangulations of ℝⁿ

Sergey Avvakumov, Roman Karasev, *Tensor rank of the determinant and periodic triangulations of ℝⁿ*,
preprint (2025).

Source: arXiv:2509.22333 — https://arxiv.org/abs/2509.22333

Formalized in this collection; the authors of the paper were not involved.

A nonzero product of n cohomology classes of a space forces many simplices of top dimension in every
triangulation. For real classes of the same odd degree the bound is the tensor rank of the
determinant. So a triangulation of ℝⁿ that is invariant under integer translations has at least
about eⁿ classes of simplices. Theorems 1.1, 1.3 and 1.5, the bound for the tensor rank, and
Propositions 3.1 to 3.3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Rank of the determinant | `TopComb.pow_div_factorial_le_detRank` | proved | The tensor rank of the determinant is at least n^(n-1)/(n-1)!, over every field of characteristic zero. |
| Theorem 1.1 | `TopComb.two_pow_le_card_cells_of_cupProd_ne_zero` | proved | A nonzero product of n classes modulo two gives at least 2^n cells. |
| After Theorem 1.1, tori | `TopComb.two_pow_le_card_cells_torus` | proved | The case of the torus. |
| After Theorem 1.1, real projective spaces | `TopComb.two_pow_le_card_cells_realProjectiveSpace` | proved | The case of real projective spaces. |
| After Theorem 1.1, complex projective spaces | `TopComb.two_pow_le_card_cells_complexProjectiveSpace` | proved | The case of complex projective spaces. |
| After Theorem 1.1, products of spheres | `TopComb.two_pow_le_card_cells_pi_sphere_two` | proved | The case of products of two-dimensional spheres. |
| After Theorem 1.1, sharpness | `TopComb.exists_card_cells_realProjectiveSpace_eq` | proved | For real projective spaces the bound is attained by a complex with n + 1 vertices. |
| Theorem 1.3 | `TopComb.detRank_le_card_cells_of_cupProd_ne_zero` | proved | For real classes of the same odd degree the bound is the tensor rank of the determinant. |
| Theorem 1.5 | `TopComb.detRank_le_encard_simplexOrbits` | proved | The number of orbits of n-simplices of a triangulation of ℝⁿ that is invariant under integer translations. |
| Proposition 3.1 | `TopComb.PeriodicTriangulations.isCrystallization_cellQuotient_sumLattice` | proved | A simplicial cell complex of the torus with n + 1 vertices. |
| Proposition 3.2 | `TopComb.PeriodicTriangulations.powerMatrix_triangulation` | proved | A triangulation of the torus with 2^(n+1) - 1 vertices. |
| Proposition 3.3 | `TopComb.PeriodicTriangulations.two_pow_sub_one_le_natAbs_det` | proved | No quotient of the standard triangulation that is a simplicial complex has fewer vertices. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.pow_div_factorial_le_detRank` | [Lean file](../../lib/TopComb/TensorRank/DeterminantBound.lean) | [Audit](../../lib/Audit/PeriodicTriangulations.lean) |
| `TopComb.two_pow_le_card_cells_of_cupProd_ne_zero` | [Lean file](../../lib/TopComb/OrderedCellComplexes/ModTwoBound.lean) | [Audit](../../lib/Audit/PeriodicTriangulations.lean) |
| `TopComb.two_pow_le_card_cells_torus` | [Lean file](../../lib/TopComb/OrderedCellComplexes/Examples.lean) | [Audit](../../lib/Audit/PeriodicTriangulations.lean) |
| `TopComb.two_pow_le_card_cells_realProjectiveSpace` | [Lean file](../../lib/TopComb/OrderedCellComplexes/Examples.lean) | [Audit](../../lib/Audit/PeriodicTriangulations.lean) |
| `TopComb.two_pow_le_card_cells_complexProjectiveSpace` | [Lean file](../../lib/TopComb/OrderedCellComplexes/Examples.lean) | [Audit](../../lib/Audit/PeriodicTriangulations.lean) |
| `TopComb.two_pow_le_card_cells_pi_sphere_two` | [Lean file](../../lib/TopComb/OrderedCellComplexes/Examples.lean) | [Audit](../../lib/Audit/PeriodicTriangulations.lean) |
| `TopComb.exists_card_cells_realProjectiveSpace_eq` | [Lean file](../../lib/TopComb/OrderedCellComplexes/ProjectiveSharpness.lean) | [Audit](../../lib/Audit/PeriodicTriangulations.lean) |
| `TopComb.detRank_le_card_cells_of_cupProd_ne_zero` | [Lean file](../../lib/TopComb/OrderedCellComplexes/DeterminantBound.lean) | [Audit](../../lib/Audit/PeriodicTriangulations.lean) |
| `TopComb.detRank_le_encard_simplexOrbits` | [Lean file](../../lib/TopComb/PeriodicTriangulations/TorusBound.lean) | [Audit](../../lib/Audit/PeriodicTriangulations.lean) |
| `TopComb.PeriodicTriangulations.isCrystallization_cellQuotient_sumLattice` | [Lean file](../../lib/TopComb/PeriodicTriangulations/TorusTriangulations.lean) | [Audit](../../lib/Audit/PeriodicTriangulations.lean) |
| `TopComb.PeriodicTriangulations.powerMatrix_triangulation` | [Lean file](../../lib/TopComb/PeriodicTriangulations/TorusTriangulations.lean) | [Audit](../../lib/Audit/PeriodicTriangulations.lean) |
| `TopComb.PeriodicTriangulations.two_pow_sub_one_le_natAbs_det` | [Lean file](../../lib/TopComb/PeriodicTriangulations/TorusTriangulations.lean) | [Audit](../../lib/Audit/PeriodicTriangulations.lean) |

## Differences from the paper

The classes in Theorem 1.1 have positive degrees.

The bound for the tensor rank has an elementary proof with exterior multiplication and contraction.

Theorem 1.5 is proved with the lexicographic order of the vertices, without subdivisions.

Infinite complexes are allowed.


## Not formalized

- The upper bounds for the tensor rank that are quoted in the introduction.
- The remark on distances of vertices.

## Sources consulted

- arXiv:2509.22333v1 (full text)
