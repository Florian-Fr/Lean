# Realizations of Gromov–Hausdorff distance

Alexander O. Ivanov, Stavros Iliadis, Alexey A. Tuzhilin, *Realizations of Gromov–Hausdorff
distance*, arXiv preprint (2016).

Source: arXiv:1603.08850 — https://arxiv.org/abs/1603.08850

Formalized in this collection; the authors of the paper were not involved.

Compact metric spaces have an optimal correspondence. It gives a common compact space in which the
Hausdorff distance equals the Gromov–Hausdorff distance, and a shortest curve between the two
spaces. The theorems and corollaries of Sections 1–3.

Formalization: TopComb library; the existence of an optimal correspondence is vendored PaperLib
code.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Section 1, pseudometric of a correspondence | `TopComb.hausdorffDist_correspondencePseudoMetric` | proved | For the pseudometric on X ⊔ Y defined by a correspondence R of finite distortion, the Hausdorff distance of X and Y is dis(R)/2. |
| Section 2, theorem (optimal correspondence) | `TopComb.exists_isOptimalCorrespondence` | proved | Nonempty compact metric spaces have a closed correspondence whose distortion is twice the Gromov–Hausdorff distance. |
| Section 2, corollary, part 2 | `TopComb.exists_pseudoMetric_hausdorffDist_eq` | proved | The Gromov–Hausdorff distance is the Hausdorff distance of X and Y for a pseudometric on X ⊔ Y that extends both metrics. |
| Section 2, corollary, part 3 | `TopComb.exists_isometry_hausdorffDist_eq` | proved | X and Y have isometric embeddings in a compact metric space such that the Hausdorff distance of the images is the Gromov–Hausdorff distance. |
| Section 3, theorem (shortest curves) | `TopComb.dist_optimalCurve` | proved | For a closed optimal correspondence R the curve t ↦ (R, ρ_t) satisfies d((R, ρ_s), (R, ρ_t)) = \|s − t\| d(X, Y) for s, t ∈ [0, 1]. |
| Section 3, shortest curves exist | `TopComb.exists_geodesic` | proved | Any two points of the Gromov–Hausdorff space are joined by a shortest curve, parametrized proportionally to arc length. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.hausdorffDist_correspondencePseudoMetric` | [Lean file](../../lib/TopComb/GromovHausdorff/OptimalCorrespondence.lean) | [Audit](../../lib/Audit/OptimalCorrespondence.lean) |
| `TopComb.exists_isOptimalCorrespondence` | [Lean file](../../lib/TopComb/GromovHausdorff/OptimalCorrespondence.lean) | [Audit](../../lib/Audit/OptimalCorrespondence.lean) |
| `TopComb.exists_pseudoMetric_hausdorffDist_eq` | [Lean file](../../lib/TopComb/GromovHausdorff/OptimalCorrespondence.lean) | [Audit](../../lib/Audit/OptimalCorrespondence.lean) |
| `TopComb.exists_isometry_hausdorffDist_eq` | [Lean file](../../lib/TopComb/GromovHausdorff/OptimalCorrespondence.lean) | [Audit](../../lib/Audit/OptimalCorrespondence.lean) |
| `TopComb.dist_optimalCurve` | [Lean file](../../lib/TopComb/GromovHausdorff/OptimalCorrespondence.lean) | [Audit](../../lib/Audit/OptimalCorrespondence.lean) |
| `TopComb.exists_geodesic` | [Lean file](../../lib/TopComb/GromovHausdorff/OptimalCorrespondence.lean) | [Audit](../../lib/Audit/OptimalCorrespondence.lean) |

## Differences from the paper

In the theorem of Section 3 the optimal correspondence is assumed to be closed, so that (R, ρ_t) is
compact. The closure of an optimal correspondence is an optimal correspondence
(TopComb.IsOptimalCorrespondence.closure).

For t = 0 and t = 1 the space (R, ρ_t) is the quotient by ρ_t = 0, which is X or Y.

Optimal correspondences are defined by distortion equal to twice the Gromov–Hausdorff distance of
Mathlib.


## Not formalized

- The auxiliary propositions on the compactness of the space of closed correspondences and the
  continuity of the distortion as separate statements.

## Sources consulted

- https://arxiv.org/abs/1603.08850 (TeX source, Sections 1–3)
