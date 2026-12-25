# On Borsuk–Ulam theorems and convex sets

M. C. Crabb, *On Borsuk–Ulam theorems and convex sets*, Mathematika 69(2), 366–370 (2023).

Source: arXiv:2108.10705 — https://arxiv.org/abs/2108.10705

Formalized in this collection; the authors of the paper were not involved.

Elementary proofs of theorems of Adams, Bush and Frick on zeros in the convex hulls of images of
small sets under odd maps, and an extension to targets ℝ^{m+n−1} with m ≤ 2^r ≤ n by the height of
the special orthogonal group. Theorems 1.1, 1.2 and 3.1, Proposition 3.3, Lemma 3.4, Corollary 3.6,
and Proposition A.1.

Formalization: TopComb library and paper package 1907.06276.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 (Adams–Bush–Frick) | `ThickeningsOrbitopes.theorem_1` | proved | An odd continuous map S¹ → ℝ^{2k+1} has the origin in the convex hull of the image of a finite set of diameter at most 2πk/(2k+1). |
| Theorem 1.1 (sharpness) | `ThickeningsOrbitopes.theorem_1_sharp` | proved | Some odd map has no such set of smaller diameter. |
| Theorem 1.2 | `TopComb.OddMaps.exists_zero_hull_of_le_two_pow` | proved | For 1 ≤ m ≤ 2^r ≤ n < 2^{r+1}, an odd continuous map from the unit sphere of ℝⁿ to ℝ^{m+n−1} has the origin in the convex hull of the image of a set of at most m + n points and of diameter at most π − arccos(1/n). |
| Theorems 1.2 and 3.1 (sharpness) | `TopComb.OddMaps.exists_odd_map_avoiding_zero_of_diam_lt` | proved | For the inclusion of the sphere in ℝᵉ, e ≥ n, no set of smaller diameter has the origin in the convex hull of its image. |
| Theorem 3.1 | `TopComb.OddMaps.exists_rotation_zero_mem_convexHull` | proved | The set in Theorem 1.2 consists of points ±g vᵢ for the vertices vᵢ of a given regular simplex and a rotation g that fixes the vectors vᵢ − v_{i+s}, i < s = n − 2^r. |
| Proposition 3.3 | `TopComb.OddMaps.exists_odd_map_avoiding_zero_of_diam_le` | proved | For even n there is an odd map from the unit sphere of ℝⁿ to ℝ^{2n} such that the origin is not in the convex hull of the image of a set of diameter at most π − arccos(1/n). |
| Lemma 3.4 | `TopComb.OddMaps.exists_diagonal_rotation_zero_mem_convexHull` | proved | For N = 2^r, r ≥ 1, an odd map from the unit sphere of ℝ^{Nn} to ℝ^{Nk+N−1} and points w₀, …, w_{Nk} of the sphere, there are a rotation g of ℝᴺ, acting diagonally, and signs such that the origin is in the convex hull of the points f(±g wᵢ). |
| Lemma 3.4 for r = 0 | `TopComb.OddMaps.exists_signs_of_finrank_lt` | proved | The case without a rotation; the map need not be continuous. |
| Corollary 3.6 | `TopComb.OddMaps.exists_points_zero_mem_convexHull` | proved | For m ≤ n there are m + n points wᵢ of the unit sphere of ℝⁿ such that for every odd map to ℝ^{m+n−1} the origin is in the convex hull of the image of a set of points ±wᵢ, of diameter at most π − arccos(1/⌊n/m⌋). |
| Proposition A.1 | `TopComb.ht_antipodalSO` | proved | For N = 2^r m with r ≥ 1 and m odd, SO(N) with the involution g ↦ −g has Stiefel–Whitney height 2^r − 1. |
| Proposition A.1 for O(N) | `TopComb.ht_antipodalO` | proved | The same height for O(N), for all r ≥ 0. |
| Theorem 1.2 for m = 2 (paper package) | `ThickeningsOrbitopes.theorem_3` | proved | An odd continuous map from the unit sphere of ℝⁿ to ℝ^{n+1} has the origin in the convex hull of the image of a finite set of diameter at most π − arccos(1/n). |
| Theorem 1.2 (sharpness, paper package) | `ThickeningsOrbitopes.theorem_3_sharp` | proved | For the inclusion of the unit sphere in ℝⁿ no set of smaller diameter has the origin in its convex hull. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `ThickeningsOrbitopes.theorem_1` | [Lean file](../../papers/1907.06276/ThickeningsOrbitopes/BorsukUlam.lean) | [Audit](../../papers/1907.06276/Audit.lean) |
| `ThickeningsOrbitopes.theorem_1_sharp` | [Lean file](../../papers/1907.06276/ThickeningsOrbitopes/BorsukUlam.lean) | [Audit](../../papers/1907.06276/Audit.lean) |
| `TopComb.OddMaps.exists_zero_hull_of_le_two_pow` | [Lean file](../../lib/TopComb/OddMaps/SimplexHulls.lean) | [Audit](../../lib/Audit/OrthogonalHeight.lean) |
| `TopComb.OddMaps.exists_odd_map_avoiding_zero_of_diam_lt` | [Lean file](../../lib/TopComb/OddMaps/SimplexHulls.lean) | [Audit](../../lib/Audit/OrthogonalHeight.lean) |
| `TopComb.OddMaps.exists_rotation_zero_mem_convexHull` | [Lean file](../../lib/TopComb/OddMaps/SimplexHulls.lean) | [Audit](../../lib/Audit/OrthogonalHeight.lean) |
| `TopComb.OddMaps.exists_odd_map_avoiding_zero_of_diam_le` | [Lean file](../../lib/TopComb/OddMaps/SimplexHullsExamples.lean) | [Audit](../../lib/Audit/OrthogonalHeight.lean) |
| `TopComb.OddMaps.exists_diagonal_rotation_zero_mem_convexHull` | [Lean file](../../lib/TopComb/OddMaps/SimplexHullsExamples.lean) | [Audit](../../lib/Audit/OrthogonalHeight.lean) |
| `TopComb.OddMaps.exists_signs_of_finrank_lt` | [Lean file](../../lib/TopComb/OddMaps/SimplexHullsExamples.lean) | [Audit](../../lib/Audit/OrthogonalHeight.lean) |
| `TopComb.OddMaps.exists_points_zero_mem_convexHull` | [Lean file](../../lib/TopComb/OddMaps/SimplexHullsExamples.lean) | [Audit](../../lib/Audit/OrthogonalHeight.lean) |
| `TopComb.ht_antipodalSO` | [Lean file](../../lib/TopComb/Index/OrthogonalHeight.lean) | [Audit](../../lib/Audit/OrthogonalHeight.lean) |
| `TopComb.ht_antipodalO` | [Lean file](../../lib/TopComb/Index/OrthogonalHeight.lean) | [Audit](../../lib/Audit/OrthogonalHeight.lean) |
| `ThickeningsOrbitopes.theorem_3` | [Lean file](../../papers/1907.06276/ThickeningsOrbitopes/BorsukUlam.lean) | [Audit](../../papers/1907.06276/Audit.lean) |
| `ThickeningsOrbitopes.theorem_3_sharp` | [Lean file](../../papers/1907.06276/ThickeningsOrbitopes/BorsukUlam.lean) | [Audit](../../papers/1907.06276/Audit.lean) |

## Differences from the paper

The set in Theorem 1.1 is any finite set of the stated diameter; the paper also gives its form
{eᵢζⁱz}. The proofs in Lean are those of arXiv:1907.06276 and use Vietoris–Rips complexes, not the
intermediate value theorem.

The main theorems are stated for a set of at most n + 1 points in Theorem 1.2; this is at most m +
n.

The proof of Theorem 1.2 uses O(2^r) with the involution g ↦ −g, so that r = 0 is included. A
theorem on the height of twisted products with spheres takes the place of the cohomology of
projective bundles.

In the proof of Proposition 3.3 a trace identity takes the place of affinely independent subsets.


## Not formalized

- Parts (iv) and (vi) of Theorem 4.2 and the remarks in Section 4 and the appendix; the function
  δ(m, n) is not defined in Lean.

## Sources consulted

- https://arxiv.org/abs/2108.10705 (TeX source)
