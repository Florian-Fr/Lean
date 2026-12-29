# Lower Bounding the Gromov–Hausdorff distance in Metric Graphs

Henry Adams, Sushovan Majhi, Fedor Manin, Žiga Virk, Nicolò Zava, *Lower Bounding the
Gromov–Hausdorff distance in Metric Graphs*, arXiv (2024).

Source: arXiv:2411.09182 — https://arxiv.org/abs/2411.09182

Formalized in this collection; the authors of the paper were not involved.

The paper compares the Gromov–Hausdorff distance between a finite metric graph and a subset with
their Hausdorff distance. For the circle of length 2π the two distances agree if the first one is
less than π/3, and this constant is the best possible. For a finite metric tree they agree if the
Hausdorff distance is larger than the directed distance from the leaves to the subset. For a finite
connected metric graph they agree under the same condition on the leaves, if the Gromov–Hausdorff
distance is less than 1/24 of the length of the shortest edge of the core. Without a condition on
the leaves there are lower bounds with half the Hausdorff distance. Theorems 3.1, 4.3, 5.1, 5.2,
6.11, 7.3 and 7.5 and Corollary 4.5. These are all theorems stated in the introduction and the two
theorems of Section 7. Corollary 6.9 on graphs without leaves is a case of Theorem 6.11.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.1 | `TopComb.GraphDistortion.small_ratio` | proved | For every ε > 0 there are a finite metric tree T and a nonempty closed subset X with positive Hausdorff distance to T such that the Gromov–Hausdorff distance of T and X is at most ε times the Hausdorff distance. |
| Theorem 4.3 | `TopComb.GraphDistortion.FiniteTree.equality` | proved | If the Hausdorff distance of a finite metric tree and a subset is larger than the directed distance from the leaves to the subset, then it is equal to the Gromov–Hausdorff distance. |
| Corollary 4.5 | `TopComb.GraphDistortion.FiniteTree.comparison` | proved | Let X and Y be subsets of a finite metric tree T, and let ε be at least the Hausdorff distance of T and Y. If the Hausdorff distance of X and Y is larger than ε plus the directed distance from the leaves to X, then the Gromov–Hausdorff distance of X and Y is at least their Hausdorff distance minus 2ε. |
| Theorem 5.1 | `TopComb.GraphDistortion.circle_lower` | proved | The Gromov–Hausdorff distance between the circle of length 2π and any subset is at least the minimum of π/3 and the Hausdorff distance. |
| Theorem 5.1, equality below π/3 | `TopComb.GraphDistortion.circle_equality` | proved | If the Gromov–Hausdorff distance between the circle of length 2π and a subset is less than π/3, then it is equal to the Hausdorff distance. |
| Theorem 5.2 | `TopComb.GraphDistortion.circle_optimal` | proved | For 0 < ε < π/6 there is a nonempty compact subset of the circle of length 2π with Hausdorff distance π/3 + ε and Gromov–Hausdorff distance π/3 to the circle. |
| Theorem 6.11 | `TopComb.GraphDistortion.FiniteGraph.equality` | proved | Let G be a finite connected metric graph with a cycle. If G has leaves, let the Hausdorff distance of G and a subset be larger than the directed distance from the leaves to the subset. If the Gromov–Hausdorff distance is less than 1/24 of the length of the shortest edge of the core, then it is equal to the Hausdorff distance. |
| Theorem 7.3 | `TopComb.GraphDistortion.FiniteTree.fractional` | proved | The Gromov–Hausdorff distance between a finite metric tree and any subset is at least the minimum of half the Hausdorff distance, a quarter of the length of the shortest leaf edge, and half the separation of the set of distances between leaves. |
| Theorem 7.5 | `TopComb.GraphDistortion.FiniteGraph.fractional` | proved | For a finite connected metric graph with a cycle, the same bound holds with 1/24 of the length of the shortest edge of the core as a further term in the minimum. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.GraphDistortion.small_ratio` | [Lean file](../../lib/TopComb/GraphDistortion/SmallRatio.lean) | [Audit](../../lib/Audit/GraphDistortion.lean) |
| `TopComb.GraphDistortion.FiniteTree.equality` | [Lean file](../../lib/TopComb/GraphDistortion/Theorems.lean) | [Audit](../../lib/Audit/GraphDistortion.lean) |
| `TopComb.GraphDistortion.FiniteTree.comparison` | [Lean file](../../lib/TopComb/GraphDistortion/Theorems.lean) | [Audit](../../lib/Audit/GraphDistortion.lean) |
| `TopComb.GraphDistortion.circle_lower` | [Lean file](../../lib/TopComb/GraphDistortion/Circle.lean) | [Audit](../../lib/Audit/GraphDistortion.lean) |
| `TopComb.GraphDistortion.circle_equality` | [Lean file](../../lib/TopComb/GraphDistortion/Theorems.lean) | [Audit](../../lib/Audit/GraphDistortion.lean) |
| `TopComb.GraphDistortion.circle_optimal` | [Lean file](../../lib/TopComb/GraphDistortion/Optimal.lean) | [Audit](../../lib/Audit/GraphDistortion.lean) |
| `TopComb.GraphDistortion.FiniteGraph.equality` | [Lean file](../../lib/TopComb/GraphDistortion/MetricGraph.lean) | [Audit](../../lib/Audit/GraphDistortion.lean) |
| `TopComb.GraphDistortion.FiniteTree.fractional` | [Lean file](../../lib/TopComb/GraphDistortion/Theorems.lean) | [Audit](../../lib/Audit/GraphDistortion.lean) |
| `TopComb.GraphDistortion.FiniteGraph.fractional` | [Lean file](../../lib/TopComb/GraphDistortion/MetricGraph.lean) | [Audit](../../lib/Audit/GraphDistortion.lean) |

## Differences from the paper

A finite metric tree is a real tree that is covered by finitely many segments. A finite metric graph
with a cycle is a length space that is given by finitely many core edges, parametrized by arc
length, and by finitely many segments that are attached one after the other. The core edges can be
loops and parallel edges. The theorems hold for every such description, in particular for the core
of the paper without vertices of degree 2.

The leaves are defined by the metric, as the isolated points of the set of all points whose removal
leaves a connected space. In a finite connected graph with more than one point these are the
vertices of degree one.

The length of the shortest leaf edge is also defined by the metric. It is the length up to the next
branch point, the core or another leaf, so vertices of degree 2 are disregarded, and a segment is a
single leaf edge. This gives the strongest form of the bounds.

The separation of a set of distances with at most one element is infinite. The paper defines it as a
minimum over pairs of distinct elements.

All distances have values in the extended nonnegative reals, and the subsets are arbitrary. The
reduction to closed subsets in the paper is not needed.

Theorem 7.5 is stated without the condition that the graph has leaves.

The proof of Theorem 5.1 does not use the Borsuk–Ulam theorem. The circle is cut at a point far from
the subset, and the order of the images of antipodal points on the resulting interval is locally
constant. The paper replaces the function by a continuous map of degree zero.

The proof of Theorem 6.11 uses cocycles with values in ℤ/2 on pairs of close points in place of a
continuous approximation of the function and the injection between simple loops. The scale 1/24 is
the same.

In the proofs of Theorems 7.3 and 7.5 all leaves are treated at once. The function gives a
permutation of the leaves, and the separation shows that it preserves distances. The paper treats
the leaves in an iteration over decreasing distances.


## Not formalized

- Proposition 4.1 on uniformly random samples.
- Corollary 4.6, the formula for the distance between an interval and a compact subset.
- The appendix, with Propositions A.1 and A.4, Theorems A.2 and A.5 and Example A.3. The theorems
  are variants of Theorems 7.3 and 7.5 with 1/5 of the Hausdorff distance and with the lengths of
  the leaf edges in place of the distances between leaves.
- Separate statements of Lemmas 6.1–6.3 and 6.7 on simple loops and continuous approximations, which
  the formal proof does not use.
- Remark 4.4 on samples that are not close to all leaves, and the open questions in Section 8.

## Sources consulted

- arXiv:2411.09182v2 (full text)
