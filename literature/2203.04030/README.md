# Calculating Gromov-Hausdorff Distance by means of Borsuk Number

Alexander O. Ivanov, Alexey A. Tuzhilin, *Calculating Gromov-Hausdorff Distance by means of Borsuk
Number*, arXiv (2022).

Source: arXiv:2203.04030 — https://arxiv.org/abs/2203.04030

Formalized in this collection; the authors of the paper were not involved.

The Borsuk number of a bounded metric space is the smallest number of parts of strictly smaller
diameter into which it can be divided. If a space has fewer points than the Borsuk number of another
space and no larger diameter, the Gromov–Hausdorff distance of the two spaces is half the diameter
of the second one. Theorems 3.1 and 4.1 and Corollaries 4.2, 4.4, 4.5 and 4.6.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.1 | `TopComb.hasSmallerPartition_iff_two_mul_correspondenceEGHDist_lt` | proved | For 2 ≤ m ≤ #X and 0 < l < diam X, the space X can be partitioned into m sets of strictly smaller diameter if and only if twice its distance to the simplex with m points and side length l is smaller than diam X. |
| Theorem 3.1, second part | `TopComb.two_mul_correspondenceEGHDist_simplex_eq_diam` | proved | If there is no such partition, twice the distance is equal to diam X. |
| Theorem 4.1 | `TopComb.two_mul_correspondenceEGHDist_eq_diam_of_card_lt_borsukCardinal` | proved | If X has fewer points than the Borsuk number of Y and diam X ≤ diam Y, then 2 d_GH(X, Y) = diam Y. |
| Theorem 4.1 for compact spaces | `TopComb.two_mul_ghDist_eq_diam_of_card_lt_borsukCardinal` | proved | The same with the Gromov–Hausdorff distance of Mathlib. |
| Section 4, simplexes | `TopComb.IsMetricSimplex.borsukCardinal_eq` | proved | The Borsuk number of a simplex with at least two points is the number of its points. |
| Corollary 4.2 | `TopComb.two_mul_correspondenceEGHDist_eq_of_card_lt_simplex` | proved | If l ≥ diam X and m > #X, the distance of X to the simplex with m points and side length l is l/2. |
| Section 4, Borsuk–Ulam property | `TopComb.isDiametricalLS_add_one_of_borsukUlam` | proved | A space with a diametrical involution for which the Borsuk–Ulam theorem holds is a diametrical space of Lusternik and Schnirelmann. |
| Section 4, Borsuk numbers of these spaces | `TopComb.IsDiametricalLS.lt_borsukCardinal` | proved | The Borsuk number of a diametrical n-space of Lusternik and Schnirelmann is greater than n. |
| Corollary 4.4 | `TopComb.IsDiametricalLS.two_mul_correspondenceEGHDist_eq_diam` | proved | If X has at most n points, Y is a diametrical n-space of Lusternik and Schnirelmann and diam X ≤ diam Y, then 2 d_GH(X, Y) = diam Y. |
| Corollary 4.5 | `TopComb.correspondenceEGHDist_scaledSpace_geoSphere` | proved | For a finite space X with at most n + 1 points and R ≥ diam X / π, the distance of X to the n-sphere of radius R with the intrinsic metric is π R / 2. |
| Corollary 4.5 for the distance of Mathlib | `TopComb.ghDist_scaledSpace_geoSphere` | proved | The same with the Gromov–Hausdorff distance of Mathlib. |
| Spheres with the intrinsic metric | `TopComb.exists_isometryEquiv_intrinsicSpace_sphere` | proved | The metric given by R times the angle is the infimum of the lengths of curves on the sphere of radius R. |
| Corollary 4.6 | `TopComb.two_mul_correspondenceEGHDist_eq_diam_of_simplex` | proved | If 2 d_GH(lΔ_m, Y) = diam Y for one 0 < l < diam Y and one m with #X < m ≤ #Y, and diam X ≤ diam Y, then 2 d_GH(X, Y) = diam Y. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.hasSmallerPartition_iff_two_mul_correspondenceEGHDist_lt` | [Lean file](../../lib/TopComb/GromovHausdorff/BorsukNumber.lean) | [Audit](../../lib/Audit/GromovHausdorffBorsukNumber.lean) |
| `TopComb.two_mul_correspondenceEGHDist_simplex_eq_diam` | [Lean file](../../lib/TopComb/GromovHausdorff/BorsukNumber.lean) | [Audit](../../lib/Audit/GromovHausdorffBorsukNumber.lean) |
| `TopComb.two_mul_correspondenceEGHDist_eq_diam_of_card_lt_borsukCardinal` | [Lean file](../../lib/TopComb/GromovHausdorff/BorsukNumber.lean) | [Audit](../../lib/Audit/GromovHausdorffBorsukNumber.lean) |
| `TopComb.two_mul_ghDist_eq_diam_of_card_lt_borsukCardinal` | [Lean file](../../lib/TopComb/GromovHausdorff/BorsukNumber.lean) | [Audit](../../lib/Audit/GromovHausdorffBorsukNumber.lean) |
| `TopComb.IsMetricSimplex.borsukCardinal_eq` | [Lean file](../../lib/TopComb/GromovHausdorff/BorsukNumber.lean) | [Audit](../../lib/Audit/GromovHausdorffBorsukNumber.lean) |
| `TopComb.two_mul_correspondenceEGHDist_eq_of_card_lt_simplex` | [Lean file](../../lib/TopComb/GromovHausdorff/BorsukNumber.lean) | [Audit](../../lib/Audit/GromovHausdorffBorsukNumber.lean) |
| `TopComb.isDiametricalLS_add_one_of_borsukUlam` | [Lean file](../../lib/TopComb/GromovHausdorff/DiametricalLusternikSchnirelmann.lean) | [Audit](../../lib/Audit/GromovHausdorffBorsukNumber.lean) |
| `TopComb.IsDiametricalLS.lt_borsukCardinal` | [Lean file](../../lib/TopComb/GromovHausdorff/DiametricalLusternikSchnirelmann.lean) | [Audit](../../lib/Audit/GromovHausdorffBorsukNumber.lean) |
| `TopComb.IsDiametricalLS.two_mul_correspondenceEGHDist_eq_diam` | [Lean file](../../lib/TopComb/GromovHausdorff/DiametricalLusternikSchnirelmann.lean) | [Audit](../../lib/Audit/GromovHausdorffBorsukNumber.lean) |
| `TopComb.correspondenceEGHDist_scaledSpace_geoSphere` | [Lean file](../../lib/TopComb/GromovHausdorff/DiametricalLusternikSchnirelmann.lean) | [Audit](../../lib/Audit/GromovHausdorffBorsukNumber.lean) |
| `TopComb.ghDist_scaledSpace_geoSphere` | [Lean file](../../lib/TopComb/GromovHausdorff/DiametricalLusternikSchnirelmann.lean) | [Audit](../../lib/Audit/GromovHausdorffBorsukNumber.lean) |
| `TopComb.exists_isometryEquiv_intrinsicSpace_sphere` | [Lean file](../../lib/TopComb/GromovHausdorff/DiametricalLusternikSchnirelmann.lean) | [Audit](../../lib/Audit/GromovHausdorffBorsukNumber.lean) |
| `TopComb.two_mul_correspondenceEGHDist_eq_diam_of_simplex` | [Lean file](../../lib/TopComb/GromovHausdorff/BorsukNumber.lean) | [Audit](../../lib/Audit/GromovHausdorffBorsukNumber.lean) |

## Differences from the paper

Corollary 4.2 has the value l/2, which follows from Theorem 4.1; the text has l.

Corollary 4.5 has the value π R / 2, which follows from Corollary 4.4 and the diameter π R of the
sphere; the text has R.

The Gromov–Hausdorff distance is half the infimum of the distortions of the correspondences, as in
Theorem 2.2. For compact spaces the statements hold for the distance of Mathlib as well.

For the spaces with a diametrical involution neither the continuity of the involution nor the
freeness is needed.

The proof of Theorem 4.1 uses maps instead of irreducible correspondences.


## Not formalized

- The theorem of Bacon (Theorem 4.3) as an equivalence for normal spaces, which the paper cites; the
  direction that is used is proved for metric spaces.
- The results on irreducible correspondences in Section 2.

## Sources consulted

- arXiv:2203.04030v1 (full text)
