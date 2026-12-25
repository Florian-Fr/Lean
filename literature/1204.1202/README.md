# Equal coefficients and tolerance in coloured Tverberg partitions

Pablo Soberón, *Equal coefficients and tolerance in coloured Tverberg partitions*, Combinatorica
35(2), 235–252; DOI 10.1007/s00493-014-2969-7 (2015).

Source: arXiv:1204.1202 — https://arxiv.org/abs/1204.1202

Formalized in this collection; the authors of the paper were not involved.

Optimal size of color classes for Tverberg partitions whose intersections use common coefficients,
with a tolerant extension. Theorems 1, 2 and 5, Corollaries 3 and 8, and the lower bound of Section
4.

Formalization: TopComb and papers/1702.05466, papers/1401.0690, papers/2612.02152; AI coding agents
under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, existence | `TopComb.exists_equal_coefficients` | proved | (k−1)d + 1 color classes of k points in ℝᵈ have a partition into k colorful sets whose convex hulls meet with equal coefficients. |
| Theorem 1, optimality | `TopComb.exists_not_meetEqually` | proved | For at most (k−1)d classes, of any number of points, there are configurations without such colorful sets. |
| Section 4, number of partitions | `TopComb.le_ncard_equal_coefficients` | proved | There are at least ((k−1)!)^((k−1)d) such partitions. |
| Theorem 2 | `TopComb.exists_equal_coefficients_tolerant` | proved | For (r+1)(k−1)d + 1 classes the colorful sets still meet with equal coefficients after the removal of any r classes; k ≥ 2 and d ≥ 2. |
| Corollary 3 | `TopComb.colored_radon_tolerant` | proved | The case k = 2 of Theorem 2. |
| Theorem 5 | `TopComb.exists_color_balanced_radon` | proved | k + d + 2 points of ℝᵈ with k colors have two disjoint subsets with intersecting convex hulls and equally many points of every color. |
| Corollary 8 | `TopComb.exists_equal_card_radon` | proved | The case of one color: d + 3 points have a Radon pair of sets with equally many points. |
| Lemma 1 of Soberón–Strausz, used for Theorem 2 | `TopComb.exists_tolerant_transversal` | proved | A tolerant version of the colorful Carathéodory theorem under a group action. |
| Theorem 1 (existence; point-set form, Theorem 8.3 of arXiv:1401.0690) | `TverbergConstraints.theorem_8_3` | proved | For r ≥ 2, the (r−1)d+1 colour classes of r points are N + 1 = r((r−1)d+1) points p v ∈ ℝᵈ with a colouring in which every class has exactly r points. Lean gives pairwise disjoint nonempty faces σ₁, …, σ_r, each with at most one point of every class, points xᵢ of the simplex supported on σᵢ with a common affine image, and equal colour masses. A face may omit a class, which then has coefficient 0 in every xᵢ and whose points can be assigned arbitrarily, so the paper's colourful partition follows. |
| Theorem 1 (existence) | `AffineTverbergType.theorem_4_1` | proved | r indexed points in each of n+1 color classes; n ≥ (r−1)d. Disjoint support points in the join encode rainbow faces with equal color weights and equal affine images. A partial rainbow face extends to a full colorful partition by assigning unused class elements to unused parts with zero weights. |
| Theorem 1 (existence) | `AdmissiblePrescribable.Final.theorem_9_4` | proved | Same join-coordinate existence formulation, for all positive r. |
| Theorem 1 (existence; broader constraint form) | `TopComb.exists_affine_equal_barycentric` | proved | Affinely mapped disjoint colored faces of a simplex, color fibers of size at most r, with common color mass; sufficient dimension (r−1)(d+1+c). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exists_equal_coefficients` | [Lean file](../../lib/TopComb/ColoredTverberg/EqualCoefficients.lean) | [Audit](../../lib/Audit/EqualCoefficients.lean) |
| `TopComb.exists_not_meetEqually` | [Lean file](../../lib/TopComb/ColoredTverberg/EqualCoefficients.lean) | [Audit](../../lib/Audit/EqualCoefficients.lean) |
| `TopComb.le_ncard_equal_coefficients` | [Lean file](../../lib/TopComb/ColoredTverberg/EqualCoefficients.lean) | [Audit](../../lib/Audit/EqualCoefficients.lean) |
| `TopComb.exists_equal_coefficients_tolerant` | [Lean file](../../lib/TopComb/ColoredTverberg/EqualCoefficients.lean) | [Audit](../../lib/Audit/EqualCoefficients.lean) |
| `TopComb.colored_radon_tolerant` | [Lean file](../../lib/TopComb/ColoredTverberg/EqualCoefficients.lean) | [Audit](../../lib/Audit/EqualCoefficients.lean) |
| `TopComb.exists_color_balanced_radon` | [Lean file](../../lib/TopComb/ColoredTverberg/BalancedRadon.lean) | [Audit](../../lib/Audit/EqualCoefficients.lean) |
| `TopComb.exists_equal_card_radon` | [Lean file](../../lib/TopComb/ColoredTverberg/BalancedRadon.lean) | [Audit](../../lib/Audit/EqualCoefficients.lean) |
| `TopComb.exists_tolerant_transversal` | [Lean file](../../lib/TopComb/Convex/TolerantCaratheodory.lean) | [Audit](../../lib/Audit/EqualCoefficients.lean) |
| `TverbergConstraints.theorem_8_3` | [Lean file](../../papers/1401.0690/TverbergConstraints/Barycentric.lean) | [Audit](../../papers/1401.0690/Audit.lean) |
| `AffineTverbergType.theorem_4_1` | [Lean file](../../papers/1702.05466/AffineTverbergType/Section4.lean) | [Audit](../../papers/1702.05466/Audit.lean) |
| `AdmissiblePrescribable.Final.theorem_9_4` | [Lean file](../../papers/2612.02152/AdmissiblePrescribable/Results/Final.lean) | [Audit](../../papers/2612.02152/Audit.lean) |
| `TopComb.exists_affine_equal_barycentric` | [Lean file](../../lib/TopComb/Tverberg/Constraints/AffineBarycentric.lean) | [Audit](../../lib/Audit/TverbergConstraints.lean) |

## Differences from the paper

Theorem 5 is proved with the Borsuk–Ulam theorem on the sphere of affine dependences; the paper
applies the ham sandwich theorem to the Gale transform.

In the constraint form TopComb.exists_affine_equal_barycentric the classes have at most r points,
there are c + 1 classes for any c, and N ≥ (r−1)(d+1+c); with c = (r−1)d and classes of exactly r
points this is the point-set form, and it holds for r ≥ 1.

The deleted-join forms read the configuration as the join [r]^{*(n+1)} of n + 1 copies of the
r-point set, one per colour class, with an affine map to ℝᵈ given by the images of its vertices and
n ≥ (r−1)d; they give r points of the deleted join with equal weight on each class, in pairwise
disjoint faces, with a common image.

The declarations of the paper packages listed last assert the existence part of Theorem 1 in other
forms.


## Not formalized

- Conjecture 4 is a conjecture in the paper.

## Sources consulted

- https://arxiv.org/pdf/1204.1202 (v3, Theorems 1–2, pp. 3–4)
- https://combinatorica.hu/issues.htm (publication venue)
- https://arxiv.org/abs/1204.1202v3 (statements compared; v3 carries no journal reference)
- arXiv:1702.05466 reference list (venue, volume, year and pages)
- TeX source of arXiv:1204.1202 (all numbered statements)
