# Equal coefficients and tolerance in coloured Tverberg partitions

Pablo Soberón, *Equal coefficients and tolerance in coloured Tverberg partitions*, Combinatorica
35(2), 235–252; DOI 10.1007/s00493-014-2969-7 (2015).

Source: arXiv:1204.1202 — https://arxiv.org/abs/1204.1202

Formalized in this collection; the authors of the paper were not involved.

Optimal size of color classes for Tverberg partitions whose intersections use common coefficients,
with a tolerant extension. The existence part of Theorem 1, using the join of r-point color classes.

Formalization: TopComb and papers/1702.05466, papers/2612.02152.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 (existence; point-set form, Theorem 8.3 of arXiv:1401.0690) | `TverbergConstraints.theorem_8_3` | proved | For r ≥ 2, the (r−1)d+1 colour classes of r points are N + 1 = r((r−1)d+1) points p v ∈ ℝᵈ with a colouring in which every class has exactly r points. Lean gives pairwise disjoint nonempty faces σ₁, …, σ_r, each with at most one point of every class, points xᵢ of the simplex supported on σᵢ with a common affine image, and equal colour masses. A face may omit a class, which then has coefficient 0 in every xᵢ and whose points can be assigned arbitrarily, so the paper's colourful partition follows. |
| Theorem 1 (existence) | `AffineTverbergType.theorem_4_1` | proved | r indexed points in each of n+1 color classes; n ≥ (r−1)d. Disjoint support points in the join encode rainbow faces with equal color weights and equal affine images. A partial rainbow face extends to a full colorful partition by assigning unused class elements to unused parts with zero weights. |
| Theorem 1 (existence) | `AdmissiblePrescribable.Final.theorem_9_4` | proved | Same join-coordinate existence formulation, for all positive r. |
| Theorem 1 (existence; broader constraint form) | `TopComb.exists_affine_equal_barycentric` | proved | Affinely mapped disjoint colored faces of a simplex, color fibers of size at most r, with common color mass; sufficient dimension (r−1)(d+1+c). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TverbergConstraints.theorem_8_3` | [Lean file](../../papers/1401.0690/TverbergConstraints/Barycentric.lean) | [Audit](../../papers/1401.0690/Audit.lean) |
| `AffineTverbergType.theorem_4_1` | [Lean file](../../papers/1702.05466/AffineTverbergType/Section4.lean) | [Audit](../../papers/1702.05466/Audit.lean) |
| `AdmissiblePrescribable.Final.theorem_9_4` | [Lean file](../../papers/2612.02152/AdmissiblePrescribable/Results/Final.lean) | [Audit](../../papers/2612.02152/Audit.lean) |
| `TopComb.exists_affine_equal_barycentric` | [Lean file](../../lib/TopComb/Tverberg/Constraints/AffineBarycentric.lean) | [Audit](../../lib/Audit/TverbergConstraints.lean) |

## Differences from the paper

The printed theorem also establishes necessity of (r−1)d+1 color classes and r points in each. These
declarations only assert existence; the formalization allows repeated vertex images and more color
classes.

In the constraint form TopComb.exists_affine_equal_barycentric the classes have at most r points,
there are c + 1 classes for any c, and N ≥ (r−1)(d+1+c); with c = (r−1)d and classes of exactly r
points this is the point-set form, and it holds for r ≥ 1.

The deleted-join forms read the configuration as the join [r]^{*(n+1)} of n + 1 copies of the
r-point set, one per colour class, with an affine map to ℝᵈ given by the images of its vertices and
n ≥ (r−1)d; they give r points of the deleted join with equal weight on each class, in pairwise
disjoint faces, with a common image.


## Not formalized

- Theorem 1's lower bound/necessity and Theorem 2's tolerance result were not found among these
  declarations; the colored Radon/Gale-transform variant is not mapped.
- The lower bound on the number of such partitions in Section 4, Corollary 3, Theorem 5 and
  Corollary 8 (the coloured Radon variants via the Gale transform) are not formalized.

## Sources consulted

- https://arxiv.org/pdf/1204.1202 (v3, Theorems 1–2, pp. 3–4)
- https://combinatorica.hu/issues.htm (publication venue)
- https://arxiv.org/abs/1204.1202v3 (statements compared; v3 carries no journal reference)
- arXiv:1702.05466 reference list (venue, volume, year and pages)
