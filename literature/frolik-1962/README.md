# On the classification of 1-dimensional manifolds

Z. Frolík, *On the classification of 1-dimensional manifolds*, Acta Universitatis Carolinae.
Mathematica et Physica 3(1), 1–4 (1962).

Source: https://dml.cz/bitstream/handle/10338.dmlcz/142137/ActaCarolinae_003-1962-1_1.pdf — https://dml.cz/bitstream/handle/10338.dmlcz/142137/ActaCarolinae_003-1962-1_1.pdf

Formalized in this collection; the authors of the paper were not involved.

Every compact connected Hausdorff one-manifold is a circle. Theorem 1, the compact case.

Formalization: TopComb, one-manifold library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, p. 1, compact case | `TopComb.OneManifold.compact_one_manifold_circle` | proved | A compact connected Hausdorff space in which every point has a neighborhood homeomorphic to ℝ is homeomorphic to the circle. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.OneManifold.compact_one_manifold_circle` | [Lean file](../../lib/TopComb/Manifold/CompactCircle.lean) | [Audit](../../lib/Audit/Literature.lean) |

## Differences from the paper

Lean uses ConnectedSpace, which includes nonemptiness. A neighborhood need not itself be open. Both
formulations omit a countability axiom.


## Not formalized

- Classification of noncompact one-manifolds.

## Sources consulted

- https://dml.cz/bitstream/handle/10338.dmlcz/142137/ActaCarolinae_003-1962-1_1.pdf (§1, definition
  and Theorem 1, printed p. 1)
