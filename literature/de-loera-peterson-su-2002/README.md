# A Polytopal Generalization of Sperner’s Lemma

J. A. De Loera, E. Peterson, F. E. Su, *A Polytopal Generalization of Sperner’s Lemma*, Journal of
Combinatorial Theory, Series A 100(1), 1–26 (2002).

Source: doi:10.1006/jcta.2002.3274 — https://doi.org/10.1006/jcta.2002.3274

Formalized in this collection; the authors of the paper were not involved.

A polytopal form of Sperner's lemma gives a lower bound on rainbow simplices in a face-respecting
triangulation. Theorem 1, pebble-set ingredient of §2; Theorem 2 follows from the pebble property by
counting but is not identified as a direct theorem.

Formalization: TopComb; AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.Polytope.polytopal_sperner` | proved | Finite geometric triangulation of a polytope with nonempty interior in finite-dimensional real normed E. Each vertex gets an extreme point of P belonging to every convex face containing the vertex; the count of injectively labeled facets is at least #extremePoints−finrank E. |
| §2 (pebble-family result underlying Theorem 2) | `TopComb.Polytope.exists_pebbles` | proved | A family of n−d points, none sharing a simplex spanned by polytope vertices, can be taken outside a prescribed finite set of affine subspaces. Any cover by vertex simplices must use at least n−d simplices. |
| Proposition 3 (surjectivity ingredient) | `TopComb.Polytope.surjOn_of_le_supporting` | proved | If a continuous map on a compact convex set with interior does not decrease any supporting linear functional at corresponding boundary points, its image covers the set. Applies to face-preserving interpolation maps. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Polytope.polytopal_sperner` | [Lean file](../../lib/TopComb/Polytope/Sperner.lean) | [Audit](../../lib/Audit/PolytopeSperner.lean) |
| `TopComb.Polytope.exists_pebbles` | [Lean file](../../lib/TopComb/Polytope/Pebbles.lean) | [Audit](../../lib/Audit/PolytopeSperner.lean) |
| `TopComb.Polytope.surjOn_of_le_supporting` | [Lean file](../../lib/TopComb/Polytope/Sperner.lean) | [Audit](../../lib/Audit/PolytopeSperner.lean) |

## Differences from the paper

Theorem 1 is stated in ambient space of dimension d; nonempty interior identifies ambient dimension
with the affine dimension, as in the paper after restricting to the affine hull. Labels are extreme
points, not integer indices.

The labels are the vertices of P themselves, so the vertices of P get pairwise distinct labels (each
vertex is its own label), as the printed hypothesis requires. A facet is counted when the labeling
is injective on its vertices (fully labeled); the conclusion is written n ≤ #{fully labeled facets}
+ d.


## Not formalized

- No separate declaration for the covering number bound of Theorem 2 or later path-following
  results/applications verified.

## Sources consulted

- https://math.hmc.edu/su/wp-content/uploads/sites/10/2019/06/A-Polytopal-Generalization.pdf
  (Theorem 1, Theorem 2 and Proposition 3 pp. 2–5)
- https://arxiv.org/abs/1706.05975 (De Loera, Goaoc, Meunier, Mustafa, Proposition 2.5, restated
  theorem)
