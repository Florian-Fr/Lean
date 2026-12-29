# Distortion from spheres into Euclidean spaces

James Dibble, *Distortion from spheres into Euclidean spaces*, preprint (2025).

Source: arXiv:2504.02276 — https://arxiv.org/abs/2504.02276

Formalized in this collection; the authors of the paper were not involved.

Every function from a round sphere of dimension n to n-dimensional Euclidean space, continuous or
not, changes some distances by a definite amount. The paper gives explicit lower bounds, which come
from a bound for the distance between the vertices of two simplices that meet. Theorems 1.1, 1.3 and
2.2, Corollaries 1.2 and 3.3, Lemmas 4.2, 4.4 and 4.5, Example 2.3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.Discontinuity.ofReal_le_mapEDistortion_sphere` | proved | Every function from the round sphere of dimension n and radius r to ℝ^n has distortion at least πr/(1 + √(1 - 2/(n + 2))) if n is even and at least πr/(1 + √(1 - 2(n + 2)/((n + 1)(n + 3)))) if n is odd. |
| Theorem 1.1, pairs of points | `TopComb.Discontinuity.exists_lt_abs_norm_sub_sub_mul_angle_sphere` | proved | For a function f on the sphere of radius r in ℝ^(n+1) and every number δ below the bound there are points x and y for which ‖f x - f y‖ and the geodesic distance r∠(x, y) differ by more than δ. |
| Corollary 1.2 | `TopComb.Discontinuity.ofReal_pi_mul_div_two_lt_mapEDistortion` | proved | For m ≤ n every function from the round sphere of dimension n and radius r to ℝ^m has distortion larger than πr/2. |
| Theorem 1.3 | `TopComb.Convex.exists_dist_vertices_le` | proved | Two simplices in ℝ^n that meet and have edges of length at most L have vertices at distance at most L√(1 - 2/(n + 2)) if n is even and at most L√(1 - 2(n + 2)/((n + 1)(n + 3))) if n is odd. |
| Theorem 1.3, sharpness | `TopComb.Convex.exists_simplices_dist_eq_meetingRatio` | proved | In ℝ^n two orthogonal regular simplices of dimensions ⌊n/2⌋ and ⌈n/2⌉ with the same barycenter attain the bound. |
| Section 1, the bounds decrease | `TopComb.Convex.meetingRatio_strictMono` | proved | The constant of Theorem 1.3 increases strictly with n, so the bounds of Theorem 1.1 decrease. |
| Section 1, continuous maps | `TopComb.Discontinuity.ofReal_pi_mul_le_mapEDistortion_of_continuous` | proved | Every continuous map from the round sphere of dimension n and radius r to ℝ^n has distortion at least πr. |
| Section 1, projections | `TopComb.Discontinuity.exists_continuous_mapEDistortion_eq` | proved | A projection to a hyperplane has distortion πr. |
| Theorem 2.2 | `TopComb.Discontinuity.ofReal_le_mapEDistortion_circle` | proved | Every function from the circle of radius r to the line has distortion at least 2πr/3. |
| Example 2.3 | `TopComb.Discontinuity.exists_mapEDistortion_circle_eq` | proved | The function with the value rθ/3 at the angle θ in [0, 2π) has distortion 2πr/3. |
| Corollary 3.3 | `TopComb.BorsukUlam.exists_inter_neg_nonempty_of_isClosed_graph` | proved | For an upper semicontinuous map F from the sphere of dimension n to the nonempty compact convex subsets of ℝ^n with values in a compact set there is a point x with F(x) ∩ F(-x) ≠ ∅. |
| Lemma 4.2 | `TopComb.Convex.exists_dist_le_of_mem_closedBall` | proved | If two sets lie in balls of radii R and S and their convex hulls meet, some distance between points of the two sets is at most √(R² + S²). |
| Lemma 4.4 | `TopComb.Convex.exists_dist_le_of_card` | proved | Two simplices of dimensions k and m that meet and have edges of length at most L have vertices at distance at most L√(1 - (1/(k + 1) + 1/(m + 1))/2). |
| Section 4, the bound of Lemma 4.4 is attained | `TopComb.Convex.exists_orthogonal_equilateral_simplices` | proved | Two orthogonal regular simplices with the same barycenter attain the bound of Lemma 4.4. |
| Lemma 4.5 | `TopComb.Convex.exists_finset_card_add_le` | proved | Two sets in a space of dimension n whose convex hulls meet have finite subsets with at most n + 2 points in total whose convex hulls meet. |
| The geodesic metric | `TopComb.Discontinuity.intrinsicEDist_sphere_radius` | proved | For n ≥ 1 the infimum of the lengths of the curves between two points of the sphere of radius r in ℝ^(n+1) is r∠(x, y). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Discontinuity.ofReal_le_mapEDistortion_sphere` | [Lean file](../../lib/TopComb/Discontinuity/SphereDistortion.lean) | [Audit](../../lib/Audit/SphereDistortion.lean) |
| `TopComb.Discontinuity.exists_lt_abs_norm_sub_sub_mul_angle_sphere` | [Lean file](../../lib/TopComb/Discontinuity/SphereDistortion.lean) | [Audit](../../lib/Audit/SphereDistortion.lean) |
| `TopComb.Discontinuity.ofReal_pi_mul_div_two_lt_mapEDistortion` | [Lean file](../../lib/TopComb/Discontinuity/SphereDistortion.lean) | [Audit](../../lib/Audit/SphereDistortion.lean) |
| `TopComb.Convex.exists_dist_vertices_le` | [Lean file](../../lib/TopComb/Convex/MeetingHulls.lean) | [Audit](../../lib/Audit/SphereDistortion.lean) |
| `TopComb.Convex.exists_simplices_dist_eq_meetingRatio` | [Lean file](../../lib/TopComb/Convex/MeetingHulls.lean) | [Audit](../../lib/Audit/SphereDistortion.lean) |
| `TopComb.Convex.meetingRatio_strictMono` | [Lean file](../../lib/TopComb/Convex/MeetingHulls.lean) | [Audit](../../lib/Audit/SphereDistortion.lean) |
| `TopComb.Discontinuity.ofReal_pi_mul_le_mapEDistortion_of_continuous` | [Lean file](../../lib/TopComb/Discontinuity/SphereDistortion.lean) | [Audit](../../lib/Audit/SphereDistortion.lean) |
| `TopComb.Discontinuity.exists_continuous_mapEDistortion_eq` | [Lean file](../../lib/TopComb/Discontinuity/SphereDistortion.lean) | [Audit](../../lib/Audit/SphereDistortion.lean) |
| `TopComb.Discontinuity.ofReal_le_mapEDistortion_circle` | [Lean file](../../lib/TopComb/Discontinuity/SphereDistortion.lean) | [Audit](../../lib/Audit/SphereDistortion.lean) |
| `TopComb.Discontinuity.exists_mapEDistortion_circle_eq` | [Lean file](../../lib/TopComb/Discontinuity/SphereDistortion.lean) | [Audit](../../lib/Audit/SphereDistortion.lean) |
| `TopComb.BorsukUlam.exists_inter_neg_nonempty_of_isClosed_graph` | [Lean file](../../lib/TopComb/BorsukUlamForms/SetValued.lean) | [Audit](../../lib/Audit/SphereDistortion.lean) |
| `TopComb.Convex.exists_dist_le_of_mem_closedBall` | [Lean file](../../lib/TopComb/Convex/MeetingHulls.lean) | [Audit](../../lib/Audit/SphereDistortion.lean) |
| `TopComb.Convex.exists_dist_le_of_card` | [Lean file](../../lib/TopComb/Convex/MeetingHulls.lean) | [Audit](../../lib/Audit/SphereDistortion.lean) |
| `TopComb.Convex.exists_orthogonal_equilateral_simplices` | [Lean file](../../lib/TopComb/Convex/MeetingHulls.lean) | [Audit](../../lib/Audit/SphereDistortion.lean) |
| `TopComb.Convex.exists_finset_card_add_le` | [Lean file](../../lib/TopComb/Convex/MeetingHulls.lean) | [Audit](../../lib/Audit/SphereDistortion.lean) |
| `TopComb.Discontinuity.intrinsicEDist_sphere_radius` | [Lean file](../../lib/TopComb/Discontinuity/SphereDistortion.lean) | [Audit](../../lib/Audit/SphereDistortion.lean) |

## Differences from the paper

The radius r is positive, and the length L in Theorem 1.3 is nonnegative, as the paper implicitly
assumes. Theorem 1.1 and Corollary 1.2 include n = 0.

Upper semicontinuity in Corollary 3.3 is stated as closedness of the graph, which is the definition
of the paper.

Lemmas 4.2, 4.4 and 4.5 are proved for sets of points without affine independence. Lemma 4.5 is
stated for the number of points in place of faces.

The proof of Theorem 1.1 applies the Borsuk–Ulam theorem to continuous maps with values in convex
hulls of values of f on small balls. The paper applies a theorem of Granas to a set-valued map.

Theorem 2.2 is derived from Theorem 1.1; the paper has a separate combinatorial proof.

The proof of Lemma 4.4 bounds the variances of the vertices around the common point; the paper uses
the theorem of Jung.


## Not formalized

- Lemma 2.1, a step of the combinatorial proof for the circle, and Lemmas 5.1, 5.3 and 5.4 with
  Remark 5.2 on the set-valued map of the paper, which the formal proof does not use.
- The theorems of Kakutani, Granas and Jung, which the paper cites.

## Sources consulted

- arXiv:2504.02276v4 (full text)
