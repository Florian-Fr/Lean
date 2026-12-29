# Gromov–Wasserstein distances and the metric approach to object matching

Facundo Mémoli, *Gromov–Wasserstein distances and the metric approach to object matching*, Found.
Comput. Math. 11 (2011), no. 4, 417–487.

Source: doi:10.1007/s10208-011-9093-5 — https://doi.org/10.1007/s10208-011-9093-5

Formalized in this collection; the authors of the paper were not involved.

The Gromov–Wasserstein distance is a metric on the isomorphism classes of compact metric measure
spaces, and it is compared with the Gromov–Hausdorff distance, with the distance of Sturm and with
invariants that are easier to compute. Theorem 5.1 (a), (b), (c), (g) and the part of (h) on the
Gromov–Wasserstein distance, and the equivalence of the topologies of the two distances.

Formalization: Library module TopComb.GromovHausdorff.MetricMeasure.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 5.1 (a), triangle inequality | `TopComb.gromovWassersteinDist_triangle` | proved | The Gromov–Wasserstein distance satisfies the triangle inequality for every exponent p ≥ 1, p = ∞ included. |
| Theorem 5.1 (a), symmetry | `TopComb.gromovWassersteinDist_comm` | proved | The distance is symmetric. |
| Theorem 5.1 (a), finite values | `TopComb.gromovWassersteinDist_ne_top` | proved | The distance of probability measures on compact spaces is finite. |
| Theorem 5.1 (a), distance zero | `TopComb.gromovWassersteinDist_eq_zero_iff` | proved | For complete separable spaces with probability measures of full support the distance is zero if and only if there is a measure preserving isometry. The paper has compact spaces. |
| Theorem 5.1 (b) | `TopComb.ghDist_le_gromovWassersteinDist_top` | proved | For compact spaces with measures of full support the distance for p = ∞ is at least the Gromov–Hausdorff distance. |
| Theorem 5.1 (c) | `TopComb.gromovWassersteinDist_le_wassersteinEDist` | proved | For two measures on one space the distance is at most the Wasserstein distance. |
| Theorem 5.1 (g), inequality | `TopComb.gromovWassersteinDist_le_transportationDist` | proved | The distance is at most the distance of Sturm for the same exponent. |
| Theorem 5.1 (g), exponent ∞ | `TopComb.transportationDist_top_eq` | proved | Both distances agree for p = ∞. |
| Theorem 5.1 (h), Gromov–Wasserstein distance | `TopComb.gromovWassersteinDist_mono_exponent` | proved | The Gromov–Wasserstein distance does not decrease in the exponent. The same statement for the distance of Sturm is not formalized. |
| Section 5.5, equivalence of the topologies | `TopComb.tendsto_gromovWassersteinDist_iff` | proved | For 1 ≤ p < ∞ and a compact limit, convergence in this distance and in the distance of Sturm agree. |
| Proposition 5.3, without an explicit bound | `TopComb.exists_transportationDist_lt` | proved-weaker | For 1 ≤ p < ∞ and a fixed compact space, a small Gromov–Wasserstein distance forces a small distance of Sturm. The paper gives an explicit bound in terms of the modulus of mass distribution. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.gromovWassersteinDist_triangle` | [Lean file](../../lib/TopComb/GromovHausdorff/MetricMeasure.lean) | [Audit](../../lib/Audit/GromovWasserstein.lean) |
| `TopComb.gromovWassersteinDist_comm` | [Lean file](../../lib/TopComb/GromovHausdorff/MetricMeasure.lean) | [Audit](../../lib/Audit/GromovWasserstein.lean) |
| `TopComb.gromovWassersteinDist_ne_top` | [Lean file](../../lib/TopComb/GromovHausdorff/MetricMeasure.lean) | [Audit](../../lib/Audit/GromovWasserstein.lean) |
| `TopComb.gromovWassersteinDist_eq_zero_iff` | [Lean file](../../lib/TopComb/GromovHausdorff/MetricMeasure.lean) | [Audit](../../lib/Audit/GromovWasserstein.lean) |
| `TopComb.ghDist_le_gromovWassersteinDist_top` | [Lean file](../../lib/TopComb/GromovHausdorff/MetricMeasure.lean) | [Audit](../../lib/Audit/GromovWasserstein.lean) |
| `TopComb.gromovWassersteinDist_le_wassersteinEDist` | [Lean file](../../lib/TopComb/GromovHausdorff/MetricMeasure.lean) | [Audit](../../lib/Audit/GromovWasserstein.lean) |
| `TopComb.gromovWassersteinDist_le_transportationDist` | [Lean file](../../lib/TopComb/GromovHausdorff/MetricMeasure.lean) | [Audit](../../lib/Audit/GromovWasserstein.lean) |
| `TopComb.transportationDist_top_eq` | [Lean file](../../lib/TopComb/GromovHausdorff/MetricMeasure.lean) | [Audit](../../lib/Audit/GromovWasserstein.lean) |
| `TopComb.gromovWassersteinDist_mono_exponent` | [Lean file](../../lib/TopComb/GromovHausdorff/MetricMeasure.lean) | [Audit](../../lib/Audit/GromovWasserstein.lean) |
| `TopComb.tendsto_gromovWassersteinDist_iff` | [Lean file](../../lib/TopComb/GromovHausdorff/MetricMeasure.lean) | [Audit](../../lib/Audit/GromovWasserstein.lean) |
| `TopComb.exists_transportationDist_lt` | [Lean file](../../lib/TopComb/GromovHausdorff/MetricMeasure.lean) | [Audit](../../lib/Audit/GromovWasserstein.lean) |

## Differences from the paper

The definition has values in the extended nonnegative numbers and is stated for arbitrary metric
measure spaces; it is half the infimum of the distortion over couplings, as in the paper. For p = ∞
the essential supremum is used, which is the supremum over the support.

Example 5.7 (4) prints the value √(π²/2 − 1) for the 2-diameter of the sphere S²; the integral has
the value π²/2 − 2, as used in Remark 5.16. The example is not formalized.

The proof of Theorem 5.3 uses p < ∞. For p = ∞ the two-point spaces with distance 1 and different
weights have pairwise distance 1/2, so that the statement concerns finite exponents.


## Not formalized

- Theorem 5.1 (d), (e), (f) and (i): two metrics on one space, approximation by random samples, the
  bounds by the p-diameters, and the comparison of two exponents; and (h) for the distance of Sturm.
- Proposition 5.1 on the p-diameters, Proposition 5.2 on the modulus of mass distribution, and the
  explicit bound of Proposition 5.3.
- Theorem 5.2 on Riemannian manifolds with bounded geometry and Theorem 5.3 on precompact families.
- The lower bounds of Section 6 by eccentricities, by the distribution of distances and by the local
  distributions of distances (Propositions 6.1–6.3, Corollaries 6.1–6.3, Lemma 6.1). TauCeti
  contains such bounds for its own distance, which has no factor 1/2; the two distances are not
  linked.
- Theorems 6.1 and 6.2, which the paper quotes for subsets of Euclidean spaces, and the
  computational part.

## Sources consulted

- https://doi.org/10.1007/s10208-011-9093-5 (the published paper; Sections 2, 4–6 and 10 compared)
