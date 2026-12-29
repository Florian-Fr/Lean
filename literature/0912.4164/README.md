# Distance k-sectors exist

Keiko Imai, Akitoshi Kawamura, Jiří Matoušek, Daniel Reem, Takeshi Tokuyama, *Distance k-sectors
exist*, Computational Geometry 43(9) (2010), 713–720 (2009).

Source: arXiv:0912.4164 — https://arxiv.org/abs/0912.4164

Formalized in this collection; the authors of the paper were not involved.

For two disjoint nonempty closed sets in a proper geodesic metric space there are k - 1 sets between
them such that each is the bisector of its two neighbors. The Main Theorem, Propositions 1, 2 and 5
with Lemmas 3, 4, 6 and 7, and the example of a space without sectors in the introduction.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Main Theorem | `TopComb.DistanceSectors.exists_isDistanceSector` | proved | Two disjoint nonempty closed sets in a proper geodesic metric space have a distance k-sector. |
| Main Theorem, Euclidean spaces | `TopComb.DistanceSectors.exists_isDistanceSector_euclideanSpace` | proved | The case of closed sets in ℝ^d. |
| Proposition 1 | `TopComb.DistanceSectors.exists_isGradation` | proved | Between two sets in a metric space there is a k-gradation. |
| Proposition 2 | `TopComb.DistanceSectors.isDistanceSector_iff_exists_isGradation` | proved | The k-sectors are the tuples of the sets R_i ∩ S_i for the k-gradations. |
| Lemma 3 | `TopComb.DistanceSectors.dominanceRegion_bisector_eq` | proved | A dominance region can be replaced by the bisector in the dominance regions with a closed set that is disjoint from it. |
| Lemma 6 | `TopComb.DistanceSectors.dominanceRegion_eq_closure_compl` | proved | In a proper strictly convex normed space the region dom(Y, X) is the closure of the complement of dom(X, Y). |
| Proposition 5 | `TopComb.DistanceSectors.isGradation_iterate` | proved | In a finite-dimensional strictly convex normed space a k-gradation is the limit of a monotone iteration. |
| Proposition 5, an initial tuple | `TopComb.DistanceSectors.isStart_least` | proved | The least tuple can be used as the start of the iteration. |
| Introduction, a space without sectors | `TopComb.DistanceSectors.not_exists_isDistanceSector_three` | proved | In the subspace {-1, 0, 1} of the line there is no 3-sector of {1} and {-1}. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.DistanceSectors.exists_isDistanceSector` | [Lean file](../../lib/TopComb/VoronoiDiagrams/DistanceSectors.lean) | [Audit](../../lib/Audit/DistanceSectors.lean) |
| `TopComb.DistanceSectors.exists_isDistanceSector_euclideanSpace` | [Lean file](../../lib/TopComb/VoronoiDiagrams/DistanceSectors.lean) | [Audit](../../lib/Audit/DistanceSectors.lean) |
| `TopComb.DistanceSectors.exists_isGradation` | [Lean file](../../lib/TopComb/VoronoiDiagrams/DistanceSectors.lean) | [Audit](../../lib/Audit/DistanceSectors.lean) |
| `TopComb.DistanceSectors.isDistanceSector_iff_exists_isGradation` | [Lean file](../../lib/TopComb/VoronoiDiagrams/DistanceSectors.lean) | [Audit](../../lib/Audit/DistanceSectors.lean) |
| `TopComb.DistanceSectors.dominanceRegion_bisector_eq` | [Lean file](../../lib/TopComb/VoronoiDiagrams/DistanceSectors.lean) | [Audit](../../lib/Audit/DistanceSectors.lean) |
| `TopComb.DistanceSectors.dominanceRegion_eq_closure_compl` | [Lean file](../../lib/TopComb/VoronoiDiagrams/DistanceSectorIteration.lean) | [Audit](../../lib/Audit/DistanceSectors.lean) |
| `TopComb.DistanceSectors.isGradation_iterate` | [Lean file](../../lib/TopComb/VoronoiDiagrams/DistanceSectorIteration.lean) | [Audit](../../lib/Audit/DistanceSectors.lean) |
| `TopComb.DistanceSectors.isStart_least` | [Lean file](../../lib/TopComb/VoronoiDiagrams/DistanceSectorIteration.lean) | [Audit](../../lib/Audit/DistanceSectors.lean) |
| `TopComb.DistanceSectors.not_exists_isDistanceSector_three` | [Lean file](../../lib/TopComb/VoronoiDiagrams/DistanceSectors.lean) | [Audit](../../lib/Audit/DistanceSectors.lean) |

## Differences from the paper

Dominance regions and bisectors are defined with extended distances; for nonempty sets the forms
with real distances are proved.

Proposition 1 is proved without the condition that the two sets are nonempty, and in spaces with a
pseudo-metric.


## Not formalized

- The example of a metric on the real line in Section 3, the example of two 3-sectors for the ℓ₁
  metric in the plane, and the remarks on uniqueness and on the computation of sectors.

## Sources consulted

- arXiv:0912.4164v1 (full text)
