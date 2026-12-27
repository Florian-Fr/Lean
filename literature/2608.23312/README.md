# Four hyperplanes do not always equipartition a mass in ℝ⁴

Pablo Soberón, *Four hyperplanes do not always equipartition a mass in ℝ⁴*, preprint (2026).

Source: arXiv:2608.23312 — https://arxiv.org/abs/2608.23312

Formalized in this collection; the authors of the paper were not involved.

There is a mass in four-dimensional space that cannot be divided into sixteen equal parts by four
hyperplanes. So the least dimension in which four hyperplanes always suffice for one mass is five.
Theorems 1, 2 and 3 and the number Δ(1, 4).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.MassPartition.exists_smooth_density_not_isEquipartitionK` | proved | A smooth positive probability density on ℝ⁴ without an equipartition by four affine hyperplanes. |
| Δ(1, 4) = 5 | `TopComb.MassPartition.massDelta_one_four` | proved | The least dimension d such that every mass on ℝ^d has an equipartition by four hyperplanes is 5. |
| Theorem 2 | `TopComb.MassPartition.FourHyperplanes.exists_symmetric_tensors_no_common_zero` | proved | Symmetric tensors of degree three and four on ℝ⁴ whose five values on an orthonormal frame never vanish together. |
| Theorem 3 | `TopComb.MassPartition.FourHyperplanes.exists_forall_not_isCommonZero` | proved | The explicit cubic and quartic forms of the paper have this property for all small positive parameters. |
| Section 2, reduction | `TopComb.MassPartition.eventually_not_isEquipartitionK_perturbation` | proved | The perturbation argument for d hyperplanes in ℝ^d. |
| Section 2, Walsh coefficients | `TopComb.MassPartition.isEquipartitionK_iff_integral_signProd` | proved | A criterion for equipartitions by integrals of products of signs, in every dimension and for every number of hyperplanes. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MassPartition.exists_smooth_density_not_isEquipartitionK` | [Lean file](../../lib/TopComb/MassPartition/FourHyperplanes/Main.lean) | [Audit](../../lib/Audit/FourHyperplanes.lean) |
| `TopComb.MassPartition.massDelta_one_four` | [Lean file](../../lib/TopComb/MassPartition/FourHyperplanes/Main.lean) | [Audit](../../lib/Audit/FourHyperplanes.lean) |
| `TopComb.MassPartition.FourHyperplanes.exists_symmetric_tensors_no_common_zero` | [Lean file](../../lib/TopComb/MassPartition/FourHyperplanes/Tensors.lean) | [Audit](../../lib/Audit/FourHyperplanes.lean) |
| `TopComb.MassPartition.FourHyperplanes.exists_forall_not_isCommonZero` | [Lean file](../../lib/TopComb/MassPartition/FourHyperplanes/Tensors.lean) | [Audit](../../lib/Audit/FourHyperplanes.lean) |
| `TopComb.MassPartition.eventually_not_isEquipartitionK_perturbation` | [Lean file](../../lib/TopComb/MassPartition/FourHyperplanes/Perturbation.lean) | [Audit](../../lib/Audit/FourHyperplanes.lean) |
| `TopComb.MassPartition.isEquipartitionK_iff_integral_signProd` | [Lean file](../../lib/TopComb/MassPartition/FourHyperplanes/WalshIntegrals.lean) | [Audit](../../lib/Audit/FourHyperplanes.lean) |

## Differences from the paper

The weight is Gaussian, in place of a function with compact support.

Compactness arguments replace the implicit function theorem.


## Not formalized

- The computer-assisted second proof.
- The remark that other distinct values in Theorem 3 work as well.

## Sources consulted

- arXiv:2608.23312v2 (full text)
