# d-Representability of simplicial complexes of fixed dimension

Martin Tancer, *d-Representability of simplicial complexes of fixed dimension*, arXiv (2011).

Source: arXiv:1107.1170 — https://arxiv.org/abs/1107.1170

Formalized in this collection; the authors of the paper were not involved.

A simplicial complex is d-representable if it is the nerve of convex sets in ℝ^d. Every complex of
dimension d is (2d + 1)-representable by a theorem of Wegner. The barycentric subdivision of the
d-skeleton of the (2d + 2)-simplex is not 2d-representable, so that the bound of Wegner is best
possible. Theorem 1.1 with its consequence in the abstract.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1, the skeleton of a simplex | `TopComb.not_isRepresentable_barycentricSubdivision_skel` | proved | The barycentric subdivision of the d-skeleton of the (2d + 2)-simplex is not 2d-representable. |
| Theorem 1.1, the van Kampen obstruction | `TopComb.not_isRepresentable_barycentricSubdivision_of_vanKampenClass_ne_zero` | proved | If the van Kampen obstruction of a complex L is not zero, the barycentric subdivision of L is not 2d-representable. |
| Abstract | `TopComb.exists_dim_eq_not_isRepresentable` | proved | For every d there is a complex of dimension d that is not 2d-representable. |
| Lemma 3.2 and the proof of Theorem 1.1 | `TopComb.IsRepresentable.exists_continuousOn_ne` | proved | If the barycentric subdivision of K is d-representable, there is a continuous map from \|K\| to ℝ^d that sends disjoint faces to disjoint sets. |
| Lemma 3.2, the map from a nerve | `TopComb.exists_continuousOn_mem_of_convex` | proved | A continuous map from the realization of the nerve of convex sets to the union of the sets. |
| Section 1, complexes that do not embed | `TopComb.not_isRepresentable_barycentricSubdivision_of_not_embeds` | proved | For d ≥ 3 the barycentric subdivision of a complex of dimension at most d that does not embed in ℝ^{2d} is not 2d-representable. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.not_isRepresentable_barycentricSubdivision_skel` | [Lean file](../../lib/TopComb/VanKampen/Representability.lean) | [Audit](../../lib/Audit/ConvexRepresentability.lean) |
| `TopComb.not_isRepresentable_barycentricSubdivision_of_vanKampenClass_ne_zero` | [Lean file](../../lib/TopComb/VanKampen/Representability.lean) | [Audit](../../lib/Audit/ConvexRepresentability.lean) |
| `TopComb.exists_dim_eq_not_isRepresentable` | [Lean file](../../lib/TopComb/VanKampen/Representability.lean) | [Audit](../../lib/Audit/ConvexRepresentability.lean) |
| `TopComb.IsRepresentable.exists_continuousOn_ne` | [Lean file](../../lib/TopComb/VanKampen/Representability.lean) | [Audit](../../lib/Audit/ConvexRepresentability.lean) |
| `TopComb.exists_continuousOn_mem_of_convex` | [Lean file](../../lib/TopComb/VanKampen/Representability.lean) | [Audit](../../lib/Audit/ConvexRepresentability.lean) |
| `TopComb.not_isRepresentable_barycentricSubdivision_of_not_embeds` | [Lean file](../../lib/TopComb/VanKampen/Representability.lean) | [Audit](../../lib/Audit/ConvexRepresentability.lean) |

## Differences from the paper

The formal statement of Theorem 1.1 has "not 2d-representable" and "nonvanishing van Kampen
obstruction", as in the abstract and in the proof; the printed theorem reads "not d-representable"
and "vanishing Van Kampen obstruction".

Different vertices may be represented by the same convex set.

The map to ℝ^{2d} is given by an explicit formula in the coordinates of a point in place of a second
barycentric subdivision.

The part on the van Kampen obstruction assumes d ≥ 1.


## Not formalized

- The theorem of Wegner that every complex of dimension d is (2d + 1)-representable, which is
  quoted.

## Sources consulted

- arXiv:1107.1170v1 (full text)
