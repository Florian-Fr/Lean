# The First Plateau for the Vietoris–Rips Coindex of Spheres

Sunhyuk Lim, Facundo Mémoli, Qingsong Wang, *The First Plateau for the Vietoris–Rips Coindex of
Spheres*, preprint (2026).

Source: arXiv:2612.10355 — https://arxiv.org/abs/2612.10355

Formalized in this collection; the authors of the paper were not involved.

The Vietoris–Rips metric thickening of the m-sphere at scale r consists of the probability measures
with finite support of diameter at most r. The threshold c(m, n) is the infimum of the scales at
which there is an odd map from the n-sphere to it. For n > m the thresholds begin with a plateau at
the diameter of an inscribed regular simplex with m + 2 vertices. The last n of the plateau is the
coindex of the join of the m-sphere with the space of these simplices. The length of the plateau
tends to infinity with m, and it is determined for m = 1, 2, 3, 4 and 7. A homological criterion for
odd maps gives a lower bound for the coindex of box complexes of graphs. Main Theorems A to D and
the Main Corollary, with the results of Sections 2 to 6 on which they depend.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Main Theorem A, Theorem 2.9 | `TopComb.Rips.Plateau.first_plateau` | proved | For every m ≥ 1 there are ε > 0 and odd maps from the join J of the m-sphere with the space of inscribed regular simplices to the thickening at the critical scale ζ, and from the thickening at scale ζ + ε to J. The coindex of J and of the thickenings at the scales from ζ to ζ + ε is q. The threshold c(m, n) is ζ exactly for m + 1 ≤ n ≤ q, and it is at least ζ + ε for n > q. |
| Main Theorem A, the cutoff | `TopComb.Rips.Plateau.coind_simplexJoin` | proved | For m ≥ 1 the coindex of J is the finite number q. |
| Main Theorem A, the last index | `TopComb.Rips.Plateau.isGreatest_cutoff` | proved | For m ≥ 1 the number q is the greatest n ≥ m + 1 with c(m, n) = ζ. |
| Main Theorem B, Theorem 3.1 | `TopComb.Rips.Plateau.coind_simplexSpace` | proved | For m ≥ 1 the coindex of the space of inscribed regular simplices is R − 1, where R is the largest Hurwitz–Radon number of the integers from 1 to m + 1. |
| Main Theorem B, the cutoff | `TopComb.Rips.Plateau.add_radonNumber_le_cutoff` | proved | For m ≥ 1 the last index q of the plateau is at least m + R. |
| Main Theorem B, lower bound for R | `TopComb.Rips.Plateau.two_mul_logb_sub_lt_radonNumber` | proved | The number R is greater than 2 log₂(m + 1) − 2. |
| Main Theorem B, upper bound for R | `TopComb.Rips.Plateau.radonNumber_le` | proved | The number R is at most 2k + 2, where k is the integer part of log₂(m + 1). |
| Theorem 3.1, table | `TopComb.Rips.Plateau.coind_simplexSpace_values` | proved | The coindex of the space of inscribed regular simplices is 1, 3, 7, 8, 9 and 11 for m from 1 to 2, 3 to 6, 7 to 14, 15 to 30, 31 to 62 and 63 to 126. |
| Main Theorem C | `TopComb.Z2.coindexGE_of_finiteCWType` | proved | Let X be a simply connected space with an involution that has the homotopy type of a finite CW complex. If its homology modulo two vanishes in the degrees i with 0 < i < n, then there is an odd map from the n-sphere to X. |
| Main Theorem C, homological connectivity | `TopComb.Z2.homologyConn_add_one_le_intCoind` | proved | The coindex of such a space is at least its homological connectivity modulo two plus one. |
| Main Theorem C, finitely generated homology | `TopComb.Z2.coindexGE_of_modTwo_homology` | proved | The same criterion for a simply connected space whose integral homology groups in degrees below n are finitely generated. |
| Main Theorem D | `TopComb.Rips.Plateau.exact_cutoffs` | proved | The last index q of the plateau is 3, 6, 7, 8 and 15 for m = 1, 2, 3, 4 and 7. For m = 4 the join J has coindex 8 and Stiefel–Whitney height 9. |
| Main Theorem D, m = 1 | `TopComb.Rips.Plateau.cutoff_one` | proved | The plateau for the circle ends at n = 3. |
| Main Theorem D, m = 2 | `TopComb.Rips.Plateau.cutoff_two` | proved | The plateau for the 2-sphere ends at n = 6. |
| Main Theorem D, m = 3 | `TopComb.Rips.Plateau.cutoff_three` | proved | The plateau for the 3-sphere ends at n = 7. |
| Main Theorem D, m = 4 | `TopComb.Rips.Plateau.cutoff_four` | proved | The plateau for the 4-sphere ends at n = 8. |
| Main Theorem D, m = 7 | `TopComb.Rips.Plateau.cutoff_seven` | proved | The plateau for the 7-sphere ends at n = 15. |
| Main Corollary, Corollary 6.2 | `TopComb.Lovasz.homologyConn_boxComplexZero_add_one_le_intCoind` | proved | For every finite graph the coindex of the box complex B₀ is at least its homological connectivity modulo two plus one. |
| Section 1, equation (4) | `TopComb.Rips.Plateau.threshold_eq_cnk` | proved | The thresholds of the metric thickenings are equal to the thresholds of the Vietoris–Rips complexes. |
| Section 1, equation (5), source | `TopComb.Rips.Plateau.threshold_mono` | proved | The threshold c(m, n) does not decrease with n. |
| Section 1, equation (5), target | `TopComb.Rips.Plateau.threshold_succ_target_le` | proved | The threshold c(m, n) does not increase with m. |
| Section 1, Gromov–Hausdorff distance | `TopComb.Rips.cnk_le_two_mul_ghDist` | proved | The threshold c(m, n) is at most twice the Gromov–Hausdorff distance between the m-sphere and the n-sphere with their geodesic metrics. |
| Section 1, Hausdorff distance | `TopComb.Rips.Plateau.simplexSpaceHomeomorph` | proved | The space of the uniform measures on the vertices of inscribed regular simplices is homeomorphic to the space of the vertex sets with the Hausdorff distance. |
| Section 1, involution | `TopComb.Rips.Plateau.simplexSpaceHomeomorph_smul` | proved | This homeomorphism is odd. |
| Section 2.2, quotient of the rotation group | `TopComb.Rips.Plateau.rotationQuotientHomeomorph` | proved | The space of the vertex sets is homeomorphic to the quotient of the rotation group SO(m + 1) by the alternating group of the vertices of a reference simplex. |
| Lemma 2.2 | `TopComb.Rips.Plateau.joinToThickening_smul` | proved | The continuous map from J to the thickening at the critical scale is odd. |
| Lemma 2.2, end of the sphere | `TopComb.Rips.Plateau.joinToThickening_sphere` | proved | It sends a point of the sphere to the point mass. |
| Lemma 2.2, end of the simplices | `TopComb.Rips.Plateau.joinToThickening_simplex` | proved | It sends a simplex to the uniform measure on its vertices. |
| Lemma 2.3 (i) | `TopComb.Rips.Plateau.integral_ne_zero_of_diam_support_lt` | proved | A probability measure on the sphere whose support has diameter less than ζ has a mean different from zero. |
| Lemma 2.3 (ii) | `TopComb.Rips.Plateau.existsUnique_zeroMeanLaw` | proved | A probability measure with mean zero and support of diameter at most ζ is the uniform measure on the vertices of a unique inscribed regular simplex. |
| Lemma 2.3, homeomorphism | `TopComb.Rips.Plateau.zeroMeanHomeomorph` | proved | The space of inscribed regular simplices is homeomorphic to the space of these measures. |
| Lemma 2.4, maximum | `TopComb.Rips.Plateau.simplexCubic_le` | proved | The third moment of a regular simplex in every direction is at most m/(m + 1)². |
| Lemma 2.4, maximizers | `TopComb.Rips.Plateau.setOf_isMaxOn_simplexCubic` | proved | The directions in which the third moment is maximal are the vertices of the simplex. |
| Lemma 2.5 | `TopComb.Rips.Plateau.exists_odd_retraction_zeroMeanMeasures` | proved | The measures with mean zero at the critical scale have an invariant open neighborhood in the space of probability measures with an odd retraction onto them. |
| Lemma 2.7 | `TopComb.exists_odd_map_quotientJoin` | proved | An odd map near the common zeros of a vector-valued odd map extends to an odd map to the join with a sphere. |
| Proposition 2.8 | `TopComb.Rips.Plateau.exists_odd_thickening_to_join` | proved | For every m ≥ 1 there are ε > 0 and an odd map from the thickening at scale ζ + ε to J. |
| Proposition 2.8, Borel measures | `TopComb.Rips.Plateau.exists_odd_measures_to_join` | proved | The map for all Borel probability measures with support of diameter at most ζ + ε. It is given by the direction of the mean if the mean is not small. |
| Theorem 2.9, scales below ζ | `TopComb.Rips.Plateau.coind_sphereThickening_of_lt` | proved | At every scale r with 0 ≤ r < ζ the coindex of the thickening is m. |
| Remark 2.10 | `TopComb.Rips.Plateau.first_plateau_complex` | proved | For the Vietoris–Rips complexes at the scales from ζ to ζ + ε, without ζ, the coindex is q. For n > q the threshold is at least ζ + ε and the Gromov–Hausdorff distance between the spheres is at least half of this number. |
| Lemma 3.2, for families of matrices | `TopComb.Adams.exists_two_pow_adamsCliffordExp_dvd` | proved | Let f be a continuous family of invertible real matrices over the n-sphere and h an involution with f(−x)h = f(x). Then the dimension of the eigenspace of h for −1 is divisible by two to the power φ(n). |
| Theorem 3.1, upper bound | `TopComb.Rips.Plateau.not_coindexGE_simplexSpace` | proved | There is no odd map from the sphere of dimension R to the space of inscribed regular simplices. |
| Corollary 3.3 | `TopComb.Rips.Plateau.threshold_eq_simplexAngle_of_le_radonNumber` | proved | For m ≥ 1 and 1 ≤ l ≤ R the threshold c(m, m + l) is ζ. |
| Corollary 3.3, width | `TopComb.Rips.Plateau.two_mul_logb_sub_two_lt_cutoff_sub` | proved | The width q − m of the plateau is greater than 2 log₂(m + 1) − 2. |
| Corollary 3.3, limit | `TopComb.Rips.Plateau.tendsto_cutoff_sub` | proved | The width of the plateau tends to infinity with m. |
| Corollary 3.4 | `TopComb.Rips.Plateau.tendsto_threshold` | proved | For every l ≥ 1 the number (m + 1)(c(m, m + l) − π/2) tends to 1 as m tends to infinity. |
| Lemma 4.1 | `TopComb.finite_odd_homotopyGroup_of_modTwo_homology` | proved | Let the integral homology of a simply connected space be finitely generated in the degrees up to N and its homology modulo two be zero in the degrees from 1 to N. Then its homotopy groups in the degrees up to N are finite of odd order. |
| Lemma 4.2, integral homology | `TopComb.Rips.Plateau.homology_simplexSpace` | proved | For m ≥ 2 the first integral homology group of the space of inscribed regular simplices is ℤ/3 for m = 2 and zero for m ≥ 3. The second is ℤ/3 for m = 4 and m = 5, and zero for m = 2, m = 3 and m ≥ 6. |
| Lemma 4.2, homology modulo two | `TopComb.Rips.Plateau.isZero_homology_simplexSpace_modTwo` | proved | For m ≥ 2 the first and the second homology group of the space of inscribed regular simplices modulo two are zero. |
| Corollary 4.3 | `TopComb.Rips.Plateau.add_four_le_cutoff` | proved | For m ≥ 2 the last index q of the plateau is at least m + 4. |
| Corollary 4.3, thresholds | `TopComb.Rips.Plateau.threshold_eq_simplexAngle_of_le_four` | proved | For m ≥ 2 and 1 ≤ l ≤ 4 the threshold c(m, m + l) is ζ. |
| Proposition 5.1 | `TopComb.Rips.Plateau.ht_simplexJoin` | proved | For m ≥ 1 the Stiefel–Whitney height of J is m + 1 plus the height of the space of inscribed regular simplices. |
| Proposition 5.2 | `TopComb.Rips.Plateau.ht_simplexSpace_bounds` | proved | Both bounds for all m ≥ 1, and the heights 1, 3 and 7 for m = 1, 3 and 7. |
| Proposition 5.2, lower bound | `TopComb.Rips.Plateau.radonNumber_sub_one_le_ht` | proved | For m ≥ 1 the Stiefel–Whitney height of the space of inscribed regular simplices is at least R − 1. |
| Proposition 5.2, upper bound | `TopComb.Rips.Plateau.heightLE_simplexSpace_kappaBin` | proved | For m ≥ 1 the Stiefel–Whitney height of the space of inscribed regular simplices is at most κ(m + 2) − 1, where κ is defined in the paper with the binary expansion of m + 2. |
| Proposition 5.2, m = 1, 3, 7 | `TopComb.Rips.Plateau.coind_eq_ht_of_odd` | proved | If m is odd and R = m + 1, then the coindex and the height of the space of inscribed regular simplices are m, and those of J are 2m + 1. |
| Corollary 5.3 | `TopComb.Rips.Plateau.cutoff_bounds` | proved | For m ≥ 1 one has m + R ≤ q ≤ ht(J), the height of J is m + 1 plus the height of the space of inscribed regular simplices, and it is at most m + κ(m + 2). For m ≥ 2 also q ≥ m + max(4, R), and c(m, m + l) is ζ for l from 1 to this maximum. |
| Corollary 5.3, lower bound | `TopComb.Rips.Plateau.add_max_le_cutoff` | proved | For m ≥ 2 the last index q is at least m plus the maximum of 4 and R. |
| Corollary 5.3, height | `TopComb.Rips.Plateau.cutoff_le_ht` | proved | For m ≥ 1 the last index q is at most m + 1 plus the height of the space of inscribed regular simplices. |
| Corollary 5.3, last bound | `TopComb.Rips.Plateau.cutoff_le_add_kappaBin` | proved | For m ≥ 1 the last index q is at most m + κ(m + 2). |
| Corollary 5.3, thresholds | `TopComb.Rips.Plateau.threshold_eq_simplexAngle_of_le_max` | proved | For m ≥ 2 and l from 1 to the maximum of 4 and R the threshold c(m, m + l) is ζ. |
| Theorem 5.5, height of the simplices | `TopComb.Rips.Plateau.ht_simplexSpace_two` | proved | For m = 2 the space of inscribed regular simplices has height 3. |
| Theorem 5.5, height of the join | `TopComb.Rips.Plateau.ht_simplexJoin_two` | proved | For m = 2 the join J has height 6. |
| Theorem 5.5, thresholds | `TopComb.Rips.Plateau.threshold_two_eq_iff` | proved | The threshold c(2, n) is ζ exactly for n = 3, 4, 5, 6. |
| Theorem 5.6 | `TopComb.Rips.Plateau.coind_lt_ht_simplexJoin_four` | proved | For m = 4 one has q = coind(J) = 8 and ht(J) = 9. The threshold c(4, n) is ζ for 5 ≤ n ≤ 8, and there is ε > 0 with c(4, n) ≥ ζ + ε for all n ≥ 9. |
| Theorem 5.6, coindex | `TopComb.Rips.Plateau.coind_simplexJoin_four` | proved | For m = 4 the join J has coindex 8. |
| Theorem 5.6, thresholds | `TopComb.Rips.Plateau.threshold_four_eq_simplexAngle_iff` | proved | The threshold c(4, n) is ζ exactly for n = 5, 6, 7, 8. |
| Lemma 5.7 | `TopComb.Z2.pull_ne_zero_of_sphere` | proved | Let X be a free space with an involution and let the power n + 1 of its characteristic class be zero. Then every odd map from the n-sphere to X is nonzero on the cohomology of degree n modulo two. |
| Lemma 5.7, second part | `TopComb.Z2.not_coindexGE_of_isZero_homology_localization` | proved | If in addition n ≥ 1 and the homology of X in degree n with coefficients in the integers localized at 2 vanishes, then there is no odd map from the n-sphere to X. |
| Lemma 5.8 | `TopComb.Rips.Plateau.isZero_homology_simplexSpace_four_localization` | proved | For m = 4 the homology of degree four of the space of inscribed regular simplices, with coefficients in the integers localized at 2, is zero. |
| Lemma 5.8, integral form | `TopComb.Rips.Plateau.nsmul_homology_simplexSpace_four` | proved | The number 45 annihilates the integral homology of degree four of this space. |
| Proposition 5.9, lower bound | `TopComb.Rips.Plateau.heightGE_simplexSpace_four` | proved | For m = 4 the fourth power of the characteristic class of the space of inscribed regular simplices is not zero. |
| Proposition 5.9 | `TopComb.Rips.Plateau.ht_simplexSpace_four` | proved | For m = 4 the space of inscribed regular simplices has height 4. |
| Corollary 5.10, m = 1, 2, 3, 7 | `TopComb.Rips.Plateau.low_dimensional_values` | proved | The coindex and the height of the space of inscribed regular simplices and of J for m = 1, 2, 3 and 7. |
| Proposition 5.4 and Corollary 5.10 | `TopComb.Rips.Plateau.low_dimensional_summary` | proved | The table of R, of the coindex and the height of the space of inscribed regular simplices, of q and of the height of J for m = 1, 2, 3, 4 and 7. In each row c(m, n) is ζ exactly for m + 1 ≤ n ≤ q, and it is greater than ζ for n > q. |
| Corollary 6.1 | `TopComb.Rips.Plateau.threshold_le_of_finset` | proved | Let A = −A be a finite set of points of the m-sphere. If its thickening at scale r < π is simply connected and its homology modulo two vanishes in the degrees i with 0 < i < n, then c(m, n) ≤ r. |
| Corollary 6.1, Vietoris–Rips complexes | `TopComb.Rips.Plateau.cnk_le_of_finset` | proved | The same bound for the thresholds of the Vietoris–Rips complexes. |
| Corollary 6.2, suspensions | `TopComb.Z2.homologyConn_suspension_add_one_le_intCoind` | proved | For every space with an involution that has the homotopy type of a finite CW complex, the coindex of the suspension is at least its homological connectivity modulo two plus one. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Rips.Plateau.first_plateau` | [Lean file](../../lib/TopComb/Rips/Plateau/FirstPlateau.lean) | [Audit](../../lib/Audit/PlateauB.lean) |
| `TopComb.Rips.Plateau.coind_simplexJoin` | [Lean file](../../lib/TopComb/Rips/Plateau/FirstPlateau.lean) | [Audit](../../lib/Audit/PlateauB.lean) |
| `TopComb.Rips.Plateau.isGreatest_cutoff` | [Lean file](../../lib/TopComb/Rips/Plateau/FirstPlateau.lean) | [Audit](../../lib/Audit/PlateauB.lean) |
| `TopComb.Rips.Plateau.coind_simplexSpace` | [Lean file](../../lib/TopComb/Rips/Plateau/ExactValues.lean) | [Audit](../../lib/Audit/PlateauD.lean) |
| `TopComb.Rips.Plateau.add_radonNumber_le_cutoff` | [Lean file](../../lib/TopComb/Rips/Plateau/ExactValues.lean) | [Audit](../../lib/Audit/PlateauD.lean) |
| `TopComb.Rips.Plateau.two_mul_logb_sub_lt_radonNumber` | [Lean file](../../lib/TopComb/Rips/Plateau/SimplexCoindex.lean) | [Audit](../../lib/Audit/PlateauD.lean) |
| `TopComb.Rips.Plateau.radonNumber_le` | [Lean file](../../lib/TopComb/Rips/Plateau/SimplexCoindex.lean) | [Audit](../../lib/Audit/PlateauSummary.lean) |
| `TopComb.Rips.Plateau.coind_simplexSpace_values` | [Lean file](../../lib/TopComb/Rips/Plateau/ExactValues.lean) | [Audit](../../lib/Audit/PlateauD.lean) |
| `TopComb.Z2.coindexGE_of_finiteCWType` | [Lean file](../../lib/TopComb/Index/HomologicalCoindex.lean) | [Audit](../../lib/Audit/PlateauA.lean) |
| `TopComb.Z2.homologyConn_add_one_le_intCoind` | [Lean file](../../lib/TopComb/Index/HomologyConnCoindex.lean) | [Audit](../../lib/Audit/PlateauA.lean) |
| `TopComb.Z2.coindexGE_of_modTwo_homology` | [Lean file](../../lib/TopComb/Index/HomologicalCoindex.lean) | [Audit](../../lib/Audit/PlateauA.lean) |
| `TopComb.Rips.Plateau.exact_cutoffs` | [Lean file](../../lib/TopComb/Rips/Plateau/Summary.lean) | [Audit](../../lib/Audit/PlateauSummary.lean) |
| `TopComb.Rips.Plateau.cutoff_one` | [Lean file](../../lib/TopComb/Rips/Plateau/ExactValues.lean) | [Audit](../../lib/Audit/PlateauD.lean) |
| `TopComb.Rips.Plateau.cutoff_two` | [Lean file](../../lib/TopComb/Rips/Plateau/ExactValues.lean) | [Audit](../../lib/Audit/PlateauD.lean) |
| `TopComb.Rips.Plateau.cutoff_three` | [Lean file](../../lib/TopComb/Rips/Plateau/ExactValues.lean) | [Audit](../../lib/Audit/PlateauD.lean) |
| `TopComb.Rips.Plateau.cutoff_four` | [Lean file](../../lib/TopComb/Rips/Plateau/JoinedGap.lean) | [Audit](../../lib/Audit/PlateauE.lean) |
| `TopComb.Rips.Plateau.cutoff_seven` | [Lean file](../../lib/TopComb/Rips/Plateau/ExactValues.lean) | [Audit](../../lib/Audit/PlateauD.lean) |
| `TopComb.Lovasz.homologyConn_boxComplexZero_add_one_le_intCoind` | [Lean file](../../lib/TopComb/Hom/BoxComplexHomologyConn.lean) | [Audit](../../lib/Audit/PlateauA.lean) |
| `TopComb.Rips.Plateau.threshold_eq_cnk` | [Lean file](../../lib/TopComb/Rips/Plateau/Threshold.lean) | [Audit](../../lib/Audit/PlateauB.lean) |
| `TopComb.Rips.Plateau.threshold_mono` | [Lean file](../../lib/TopComb/Rips/Plateau/Threshold.lean) | [Audit](../../lib/Audit/PlateauB.lean) |
| `TopComb.Rips.Plateau.threshold_succ_target_le` | [Lean file](../../lib/TopComb/Rips/Plateau/Threshold.lean) | [Audit](../../lib/Audit/PlateauB.lean) |
| `TopComb.Rips.cnk_le_two_mul_ghDist` | [Lean file](../../lib/TopComb/GromovHausdorff/SphereThresholds.lean) | [Audit](../../lib/Audit/PlateauB.lean) |
| `TopComb.Rips.Plateau.simplexSpaceHomeomorph` | [Lean file](../../lib/TopComb/Rips/Plateau/HausdorffTopology.lean) | [Audit](../../lib/Audit/PlateauB.lean) |
| `TopComb.Rips.Plateau.simplexSpaceHomeomorph_smul` | [Lean file](../../lib/TopComb/Rips/Plateau/HausdorffTopology.lean) | [Audit](../../lib/Audit/PlateauB.lean) |
| `TopComb.Rips.Plateau.rotationQuotientHomeomorph` | [Lean file](../../lib/TopComb/Rips/Plateau/HausdorffTopology.lean) | [Audit](../../lib/Audit/PlateauB.lean) |
| `TopComb.Rips.Plateau.joinToThickening_smul` | [Lean file](../../lib/TopComb/Rips/Plateau/JoinToThickening.lean) | [Audit](../../lib/Audit/PlateauB.lean) |
| `TopComb.Rips.Plateau.joinToThickening_sphere` | [Lean file](../../lib/TopComb/Rips/Plateau/JoinToThickening.lean) | [Audit](../../lib/Audit/PlateauB.lean) |
| `TopComb.Rips.Plateau.joinToThickening_simplex` | [Lean file](../../lib/TopComb/Rips/Plateau/JoinToThickening.lean) | [Audit](../../lib/Audit/PlateauB.lean) |
| `TopComb.Rips.Plateau.integral_ne_zero_of_diam_support_lt` | [Lean file](../../lib/TopComb/Rips/Plateau/ZeroMean.lean) | [Audit](../../lib/Audit/PlateauC.lean) |
| `TopComb.Rips.Plateau.existsUnique_zeroMeanLaw` | [Lean file](../../lib/TopComb/Rips/Plateau/ZeroMean.lean) | [Audit](../../lib/Audit/PlateauC.lean) |
| `TopComb.Rips.Plateau.zeroMeanHomeomorph` | [Lean file](../../lib/TopComb/Rips/Plateau/ZeroMean.lean) | [Audit](../../lib/Audit/PlateauC.lean) |
| `TopComb.Rips.Plateau.simplexCubic_le` | [Lean file](../../lib/TopComb/Rips/Plateau/ThirdMoment.lean) | [Audit](../../lib/Audit/PlateauC.lean) |
| `TopComb.Rips.Plateau.setOf_isMaxOn_simplexCubic` | [Lean file](../../lib/TopComb/Rips/Plateau/ThirdMoment.lean) | [Audit](../../lib/Audit/PlateauC.lean) |
| `TopComb.Rips.Plateau.exists_odd_retraction_zeroMeanMeasures` | [Lean file](../../lib/TopComb/Rips/Plateau/SimplexRecovery.lean) | [Audit](../../lib/Audit/PlateauC.lean) |
| `TopComb.exists_odd_map_quotientJoin` | [Lean file](../../lib/TopComb/Index/SphereJoinGluing.lean) | [Audit](../../lib/Audit/PlateauC.lean) |
| `TopComb.Rips.Plateau.exists_odd_thickening_to_join` | [Lean file](../../lib/TopComb/Rips/Plateau/ThickeningToJoin.lean) | [Audit](../../lib/Audit/PlateauC.lean) |
| `TopComb.Rips.Plateau.exists_odd_measures_to_join` | [Lean file](../../lib/TopComb/Rips/Plateau/ThickeningToJoin.lean) | [Audit](../../lib/Audit/PlateauC.lean) |
| `TopComb.Rips.Plateau.coind_sphereThickening_of_lt` | [Lean file](../../lib/TopComb/Rips/Plateau/FirstPlateau.lean) | [Audit](../../lib/Audit/PlateauB.lean) |
| `TopComb.Rips.Plateau.first_plateau_complex` | [Lean file](../../lib/TopComb/Rips/Plateau/FirstPlateau.lean) | [Audit](../../lib/Audit/PlateauB.lean) |
| `TopComb.Adams.exists_two_pow_adamsCliffordExp_dvd` | [Lean file](../../lib/TopComb/Adams/RealOddFamilies.lean) | [Audit](../../lib/Audit/PlateauF.lean) |
| `TopComb.Rips.Plateau.not_coindexGE_simplexSpace` | [Lean file](../../lib/TopComb/Rips/Plateau/SimplexCoindexUpper.lean) | [Audit](../../lib/Audit/PlateauF.lean) |
| `TopComb.Rips.Plateau.threshold_eq_simplexAngle_of_le_radonNumber` | [Lean file](../../lib/TopComb/Rips/Plateau/PlateauWidth.lean) | [Audit](../../lib/Audit/PlateauD.lean) |
| `TopComb.Rips.Plateau.two_mul_logb_sub_two_lt_cutoff_sub` | [Lean file](../../lib/TopComb/Rips/Plateau/ExactValues.lean) | [Audit](../../lib/Audit/PlateauD.lean) |
| `TopComb.Rips.Plateau.tendsto_cutoff_sub` | [Lean file](../../lib/TopComb/Rips/Plateau/ExactValues.lean) | [Audit](../../lib/Audit/PlateauD.lean) |
| `TopComb.Rips.Plateau.tendsto_threshold` | [Lean file](../../lib/TopComb/Rips/Plateau/PlateauWidth.lean) | [Audit](../../lib/Audit/PlateauD.lean) |
| `TopComb.finite_odd_homotopyGroup_of_modTwo_homology` | [Lean file](../../lib/TopComb/Homotopy/FiniteGeneration/SubmonoidTorsion.lean) | [Audit](../../lib/Audit/PlateauA.lean) |
| `TopComb.Rips.Plateau.homology_simplexSpace` | [Lean file](../../lib/TopComb/Rips/Plateau/LowHomology.lean) | [Audit](../../lib/Audit/PlateauLemma42.lean) |
| `TopComb.Rips.Plateau.isZero_homology_simplexSpace_modTwo` | [Lean file](../../lib/TopComb/Rips/Plateau/LowHomology.lean) | [Audit](../../lib/Audit/PlateauLemma42.lean) |
| `TopComb.Rips.Plateau.add_four_le_cutoff` | [Lean file](../../lib/TopComb/Rips/Plateau/ExactValues.lean) | [Audit](../../lib/Audit/PlateauD.lean) |
| `TopComb.Rips.Plateau.threshold_eq_simplexAngle_of_le_four` | [Lean file](../../lib/TopComb/Rips/Plateau/PlateauWidth.lean) | [Audit](../../lib/Audit/PlateauD.lean) |
| `TopComb.Rips.Plateau.ht_simplexJoin` | [Lean file](../../lib/TopComb/Rips/Plateau/JoinHeight.lean) | [Audit](../../lib/Audit/PlateauE.lean) |
| `TopComb.Rips.Plateau.ht_simplexSpace_bounds` | [Lean file](../../lib/TopComb/Rips/Plateau/Summary.lean) | [Audit](../../lib/Audit/PlateauSummary.lean) |
| `TopComb.Rips.Plateau.radonNumber_sub_one_le_ht` | [Lean file](../../lib/TopComb/Rips/Plateau/Summary.lean) | [Audit](../../lib/Audit/PlateauSummary.lean) |
| `TopComb.Rips.Plateau.heightLE_simplexSpace_kappaBin` | [Lean file](../../lib/TopComb/Rips/Plateau/SimplexHeightUpper.lean) | [Audit](../../lib/Audit/PlateauF2.lean) |
| `TopComb.Rips.Plateau.coind_eq_ht_of_odd` | [Lean file](../../lib/TopComb/Rips/Plateau/JoinCoindexValues.lean) | [Audit](../../lib/Audit/PlateauD.lean) |
| `TopComb.Rips.Plateau.cutoff_bounds` | [Lean file](../../lib/TopComb/Rips/Plateau/Summary.lean) | [Audit](../../lib/Audit/PlateauSummary.lean) |
| `TopComb.Rips.Plateau.add_max_le_cutoff` | [Lean file](../../lib/TopComb/Rips/Plateau/ExactValues.lean) | [Audit](../../lib/Audit/PlateauD.lean) |
| `TopComb.Rips.Plateau.cutoff_le_ht` | [Lean file](../../lib/TopComb/Rips/Plateau/ExactValues.lean) | [Audit](../../lib/Audit/PlateauD.lean) |
| `TopComb.Rips.Plateau.cutoff_le_add_kappaBin` | [Lean file](../../lib/TopComb/Rips/Plateau/Summary.lean) | [Audit](../../lib/Audit/PlateauSummary.lean) |
| `TopComb.Rips.Plateau.threshold_eq_simplexAngle_of_le_max` | [Lean file](../../lib/TopComb/Rips/Plateau/PlateauWidth.lean) | [Audit](../../lib/Audit/PlateauD.lean) |
| `TopComb.Rips.Plateau.ht_simplexSpace_two` | [Lean file](../../lib/TopComb/Rips/Plateau/JoinCoindexValues.lean) | [Audit](../../lib/Audit/PlateauD.lean) |
| `TopComb.Rips.Plateau.ht_simplexJoin_two` | [Lean file](../../lib/TopComb/Rips/Plateau/JoinCoindexValues.lean) | [Audit](../../lib/Audit/PlateauD.lean) |
| `TopComb.Rips.Plateau.threshold_two_eq_iff` | [Lean file](../../lib/TopComb/Rips/Plateau/ExactValues.lean) | [Audit](../../lib/Audit/PlateauD.lean) |
| `TopComb.Rips.Plateau.coind_lt_ht_simplexJoin_four` | [Lean file](../../lib/TopComb/Rips/Plateau/Summary.lean) | [Audit](../../lib/Audit/PlateauSummary.lean) |
| `TopComb.Rips.Plateau.coind_simplexJoin_four` | [Lean file](../../lib/TopComb/Rips/Plateau/JoinedGap.lean) | [Audit](../../lib/Audit/PlateauE.lean) |
| `TopComb.Rips.Plateau.threshold_four_eq_simplexAngle_iff` | [Lean file](../../lib/TopComb/Rips/Plateau/JoinedGap.lean) | [Audit](../../lib/Audit/PlateauE.lean) |
| `TopComb.Z2.pull_ne_zero_of_sphere` | [Lean file](../../lib/TopComb/Index/OddMapsTopDegree.lean) | [Audit](../../lib/Audit/PlateauE.lean) |
| `TopComb.Z2.not_coindexGE_of_isZero_homology_localization` | [Lean file](../../lib/TopComb/Index/OddMapsTopDegree.lean) | [Audit](../../lib/Audit/PlateauE.lean) |
| `TopComb.Rips.Plateau.isZero_homology_simplexSpace_four_localization` | [Lean file](../../lib/TopComb/Rips/Plateau/FourthHomology.lean) | [Audit](../../lib/Audit/PlateauE.lean) |
| `TopComb.Rips.Plateau.nsmul_homology_simplexSpace_four` | [Lean file](../../lib/TopComb/Rips/Plateau/FourthHomology.lean) | [Audit](../../lib/Audit/PlateauE.lean) |
| `TopComb.Rips.Plateau.heightGE_simplexSpace_four` | [Lean file](../../lib/TopComb/Rips/Plateau/FiveSimplexHeight.lean) | [Audit](../../lib/Audit/PlateauA2.lean) |
| `TopComb.Rips.Plateau.ht_simplexSpace_four` | [Lean file](../../lib/TopComb/Rips/Plateau/FiveSimplexHeightValue.lean) | [Audit](../../lib/Audit/PlateauA2.lean) |
| `TopComb.Rips.Plateau.low_dimensional_values` | [Lean file](../../lib/TopComb/Rips/Plateau/ExactValues.lean) | [Audit](../../lib/Audit/PlateauD.lean) |
| `TopComb.Rips.Plateau.low_dimensional_summary` | [Lean file](../../lib/TopComb/Rips/Plateau/Summary.lean) | [Audit](../../lib/Audit/PlateauSummary.lean) |
| `TopComb.Rips.Plateau.threshold_le_of_finset` | [Lean file](../../lib/TopComb/Rips/Plateau/FiniteSubsets.lean) | [Audit](../../lib/Audit/PlateauA.lean) |
| `TopComb.Rips.Plateau.cnk_le_of_finset` | [Lean file](../../lib/TopComb/Rips/Plateau/FiniteSubsets.lean) | [Audit](../../lib/Audit/PlateauA.lean) |
| `TopComb.Z2.homologyConn_suspension_add_one_le_intCoind` | [Lean file](../../lib/TopComb/Index/HomologyConnCoindex.lean) | [Audit](../../lib/Audit/PlateauA.lean) |

## Differences from the paper

The space of inscribed regular simplices is formalized as the space of their uniform measures with
the Wasserstein metric. The paper uses the vertex sets with the Hausdorff distance. The two spaces
are homeomorphic by an odd map.

The odd map of Lemma 2.2 has the same values at both ends of the join as in the paper, but other
weights between the ends. The join parameter runs in the opposite direction.

In Lemma 2.3 the support is found with the theorem of Carathéodory and the known classification of
finite supports. The paper uses second moments.

In Lemma 2.5 the inverse of the third moment is extended to an equivariant map on a neighborhood by
a general extension theorem. The paper uses a tubular neighborhood of the orbit of a tensor.

In Lemma 2.7 the space Y need not be compact and the space B need not be metrizable.

The coindex of J is finite because J is compact and its involution is free. The paper uses the
dimension of a triangulation.

Lemma 3.2 is formalized for families of invertible matrices in place of the bundles that they
trivialize. The divisibility is proved with index bundles along Hopf maps. The paper cites the
theorem of J. F. Adams on the real K-theory of projective spaces.

In Theorem C and its corollaries the involution need not be free. The condition n ≥ 2 is not needed,
and only finitely generated integral homology in degrees below n is used.

Lemma 4.2 is proved with central extensions of the binary alternating groups, the inverse images of
the alternating groups in the spin groups. An extension is split by lifts of the 3-cycles that are
compatible with conjugation. For m = 4 and m = 5 the commutator of the lifts of two disjoint
3-cycles is used, and an explicit triple cover by permutations of 45 points. The paper uses the
Schur multipliers of the alternating groups.

For m ≥ 3 the bound q ≥ m + 4 follows from R ≥ 4. The homological criterion is used for m = 2, where
the integral homology of the thickening at the critical scale is known. The paper uses the criterion
for all m ≥ 2.

If m + 2 is a power of two, the upper bound of Proposition 5.2 is proved with the partitions of the
vertices into two halves. The paper uses the unordered pairs of vertices. In the other cases a
statement on multiples of a line bundle replaces the Whitney product formula.

For m = 1, 3 and 7 the upper bound for the height comes from the covering by simplices with a marked
vertex, which has the odd degree m + 2. The paper uses the general bound of Proposition 5.2.

In Proposition 5.9 the lower bound for the height uses three homogeneous spaces of the rotation
group of ℝ⁵ and paths of rotations. The paper uses a closed manifold of dimension four with odd maps
to the space of simplices and to the 4-sphere.

Lemma 5.8 is proved with a quaternion subgroup of order 16 and transfer. The paper cites the
homology of the group SL₂(9).

Corollary 6.1 holds for all m and n and all r with 0 ≤ r < π.


## Not formalized

- Section 4.4 on the comparison with the classical connectivity bound, with its table and the
  homology of degree three.
- The remarks on related constructions, in particular Remark 2.6, and the comparison with the
  colevel of the orthogonal group after Theorem 3.1.
- Lemma A.1 on the vector bundle of the defining representation, an auxiliary result in the
  appendix. The proof of Proposition 5.2 uses a statement on multiples of a line bundle in its
  place.
- Appendix B.1 on the use of simplicial boundary matrices and spanning trees to check the hypotheses
  of Corollary 6.1.
- The open questions of Section 7: the cutoffs for other m, for example 9 ≤ q ≤ 11 for m = 5 and 10
  ≤ q ≤ 14 for m = 6, the dimensions in which the coindex and the height of J differ, the growth of
  the plateau, and an explicit value for ε.

## Sources consulted

- arXiv:2612.10355v1 (full text)
