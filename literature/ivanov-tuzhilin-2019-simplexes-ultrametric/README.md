# The Gromov–Hausdorff distances between simplexes and ultrametric spaces

Alexander O. Ivanov, Alexey A. Tuzhilin, *The Gromov–Hausdorff distances between simplexes and
ultrametric spaces*, arXiv preprint (2019).

Source: arXiv:1907.03828 — https://arxiv.org/abs/1907.03828

Formalized in this collection; the authors of the paper were not involved.

Formulas for the Gromov–Hausdorff distance between a bounded metric space and a simplex, a metric
space with only one nonzero distance, and an explicit formula for finite ultrametric spaces. All
results proved in the paper.

Formalization: Library modules TopComb.GromovHausdorff.Simplex and
TopComb.GromovHausdorff.Ultrametric.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Proposition 1.1 | `TopComb.two_mul_correspondenceEGHDist_of_unique` | proved | Twice the distance of a bounded space to the one-point space is its diameter. |
| Theorem 1.2 | `TopComb.two_mul_correspondenceEGHDist_simplex_of_card_lt` | proved | For a simplex with distances λ and more points than X, twice the distance is max{λ, diam X − λ}. |
| Proposition 1.3 | `TopComb.two_mul_correspondenceEGHDist_simplex` | proved | For a simplex of at least 2 and at most #X points, twice the distance is the infimum of max{diam D, λ − α(D), diam X − λ} over the partitions D. |
| Theorem 2.5 | `TopComb.two_mul_correspondenceEGHDist_simplex_extreme` | proved | The same formula with the infimum over the extreme points of the closure of the set of pairs (α(D), diam D). |
| Theorem 3.1 | `TopComb.isUltrametricDist_iff_isGreatest_edgeLength` | proved | A finite metric space is ultrametric if and only if every distance is the largest edge length on the path in a minimal spanning tree. |
| Corollary 3.2 | `TopComb.diam_eq_spectrumLength_one` | proved | The diameter of a finite ultrametric space is the largest edge length of a minimal spanning tree. |
| Theorem 3.3 | `TopComb.two_mul_correspondenceEGHDist_simplex_ultrametric` | proved | For an ultrametric space X with n points and a simplex with 1 < m ≤ n points and distances λ, twice the distance is max{σ_m, λ − σ_(m−1), σ_1 − λ}, with the spectrum σ. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.two_mul_correspondenceEGHDist_of_unique` | [Lean file](../../lib/TopComb/GromovHausdorff/Simplex.lean) | [Audit](../../lib/Audit/GromovHausdorffSimplex.lean) |
| `TopComb.two_mul_correspondenceEGHDist_simplex_of_card_lt` | [Lean file](../../lib/TopComb/GromovHausdorff/Simplex.lean) | [Audit](../../lib/Audit/GromovHausdorffSimplex.lean) |
| `TopComb.two_mul_correspondenceEGHDist_simplex` | [Lean file](../../lib/TopComb/GromovHausdorff/Simplex.lean) | [Audit](../../lib/Audit/GromovHausdorffSimplex.lean) |
| `TopComb.two_mul_correspondenceEGHDist_simplex_extreme` | [Lean file](../../lib/TopComb/GromovHausdorff/Simplex.lean) | [Audit](../../lib/Audit/GromovHausdorffSimplex.lean) |
| `TopComb.isUltrametricDist_iff_isGreatest_edgeLength` | [Lean file](../../lib/TopComb/GromovHausdorff/Ultrametric.lean) | [Audit](../../lib/Audit/GromovHausdorffSimplex.lean) |
| `TopComb.diam_eq_spectrumLength_one` | [Lean file](../../lib/TopComb/GromovHausdorff/Ultrametric.lean) | [Audit](../../lib/Audit/GromovHausdorffSimplex.lean) |
| `TopComb.two_mul_correspondenceEGHDist_simplex_ultrametric` | [Lean file](../../lib/TopComb/GromovHausdorff/Ultrametric.lean) | [Audit](../../lib/Audit/GromovHausdorffSimplex.lean) |

## Differences from the paper

The distance is the infimum of half the distortion of correspondences, with values in [0, ∞]. The
two spaces lie in the same universe.

The formula with partitions is stated for simplexes with at least two points, because the least
distance between the sets of a partition into one set is an infimum over the empty set.

The spectrum is defined by the edge lengths of any minimal spanning tree in decreasing order. The
case m = n of the last theorem is included with the convention of the paper.


## Not formalized

- Theorem 1.6 and Proposition 1.7, which the paper quotes from other works: the formula for the
  minimal spanning tree by distances to simplexes and the independence of the spectrum of the choice
  of the tree.

## Sources consulted

- https://arxiv.org/abs/1907.03828
