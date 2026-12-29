# A Borsuk–Ulam theorem for well separated maps

M. C. Crabb, *A Borsuk–Ulam theorem for well separated maps*, arXiv (2024).

Source: arXiv:2401.02209 — https://arxiv.org/abs/2401.02209

Formalized in this collection; the authors of the paper were not involved.

By the Borsuk–Ulam theorem, m continuous odd functions on the m-dimensional sphere have a common
zero. If the functions satisfy a separation property, they take all combinations of values between
-1 and 1. This gives results on functions on the sphere that are divided by a hyperplane in
prescribed ratios. Theorem 1, Remark 2, Example 3, Corollary 4 and Example 5.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.BorsukUlam.Icc_subset_range_of_wellSeparated` | proved | If m continuous odd functions on the unit sphere of a Euclidean space of dimension greater than m are well separated, the image of the map with these coordinates contains the cube [-1, 1]^m. |
| Remark 2 | `TopComb.BorsukUlam.wellSeparated_iff_exists_one_le` | proved | One continuous odd function on the circle is well separated if and only if it has a value at least 1. |
| Example 3 | `TopComb.BorsukUlam.wellSeparated_of_hyperplane` | proved | The functions are well separated if there is a hyperplane such that at every unit vector of it one of the functions has absolute value at least 1. |
| Corollary 4 with condition (a) | `TopComb.HemisphereIntegrals.exists_hemisphereDiff_eq_of_hyperplane` | proved | For continuous functions with integral 1 on the sphere that satisfy condition (a), all differences in [-1, 1] of the integrals over opposite hemispheres occur at the same time. |
| Corollary 4 with condition (b) | `TopComb.HemisphereIntegrals.exists_hemisphereDiff_eq_of_signVectors` | proved | The same under condition (b), with a unit vector for every subset of the functions. |
| Example 5, condition (a) | `TopComb.HemisphereIntegrals.hyperplane_condition_of_concentrated` | proved | Functions concentrated near the vectors e_1, …, e_m of an orthonormal basis satisfy condition (a). |
| Example 5, condition (b) | `TopComb.HemisphereIntegrals.signVectors_condition_of_concentrated` | proved | These functions satisfy condition (b). |
| Example 5, existence | `TopComb.HemisphereIntegrals.exists_concentrated` | proved | Continuous functions of this kind with integral 1 exist. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.BorsukUlam.Icc_subset_range_of_wellSeparated` | [Lean file](../../lib/TopComb/BorsukUlamForms/WellSeparatedMaps.lean) | [Audit](../../lib/Audit/WellSeparatedMaps.lean) |
| `TopComb.BorsukUlam.wellSeparated_iff_exists_one_le` | [Lean file](../../lib/TopComb/BorsukUlamForms/WellSeparatedMaps.lean) | [Audit](../../lib/Audit/WellSeparatedMaps.lean) |
| `TopComb.BorsukUlam.wellSeparated_of_hyperplane` | [Lean file](../../lib/TopComb/BorsukUlamForms/WellSeparatedMaps.lean) | [Audit](../../lib/Audit/WellSeparatedMaps.lean) |
| `TopComb.HemisphereIntegrals.exists_hemisphereDiff_eq_of_hyperplane` | [Lean file](../../lib/TopComb/MassPartition/HemisphereIntegrals.lean) | [Audit](../../lib/Audit/WellSeparatedMaps.lean) |
| `TopComb.HemisphereIntegrals.exists_hemisphereDiff_eq_of_signVectors` | [Lean file](../../lib/TopComb/MassPartition/HemisphereIntegrals.lean) | [Audit](../../lib/Audit/WellSeparatedMaps.lean) |
| `TopComb.HemisphereIntegrals.hyperplane_condition_of_concentrated` | [Lean file](../../lib/TopComb/MassPartition/ConcentratedFunctions.lean) | [Audit](../../lib/Audit/WellSeparatedMaps.lean) |
| `TopComb.HemisphereIntegrals.signVectors_condition_of_concentrated` | [Lean file](../../lib/TopComb/MassPartition/ConcentratedFunctions.lean) | [Audit](../../lib/Audit/WellSeparatedMaps.lean) |
| `TopComb.HemisphereIntegrals.exists_concentrated` | [Lean file](../../lib/TopComb/MassPartition/ConcentratedFunctions.lean) | [Audit](../../lib/Audit/WellSeparatedMaps.lean) |

## Differences from the paper

Theorem 1 and condition (a) of Corollary 4 are proved for every dimension greater than m; the paper
has dimension m + 1.

Remark 2 has a value at least 1; the text has a value greater than 1.

In the proof of Corollary 4 with condition (b) open convex cones replace contractible open subsets
of the sphere.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- arXiv:2401.02209v1 (full text)
