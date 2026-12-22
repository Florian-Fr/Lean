# Differentiable manifolds

H. Whitney, *Differentiable manifolds*, Annals of Mathematics (2) 37, 645–680 (1936).

Source: https://people.math.osu.edu/davis.12/courses/6701/whitney36.pdf — https://people.math.osu.edu/davis.12/courses/6701/whitney36.pdf

Formalized in this collection; the authors of the paper were not involved.

Whitney realizes a differentiable n-manifold in Euclidean space of dimension 2n + 1 and gives an
immersed version in dimension 2n. Compact smooth case of the embedding and immersion assertions of
Theorem 1.

Formalization: TopComb, Whitney embedding library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, p. 646, compact smooth case | `TopComb.StrongWhitney.compact_embedding_immersion` | proved-weaker | A compact smooth Hausdorff p-manifold has a smooth proper closed embedding with injective differential in dimension 2p + 1. For p ≥ 1 it also has a proper self-transverse immersion in dimension 2p with fibers of size at most two. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.StrongWhitney.compact_embedding_immersion` | [Lean file](../../lib/TopComb/Manifold/StrongWhitney/CompactWhitney.lean) | [Audit](../../lib/Audit/Literature.lean) |

## Differences from the paper

Whitney treats Cʳ manifolds for r ≥ 1, including noncompact manifolds. The theorem itself specifies
an analytic image, closed in the ambient space, and allows regular self-intersections in dimension
2n. The paragraph on p. 647 specifies at most two sheets with independent tangent planes.


## Not formalized

- Finite differentiability, analytic realization, the noncompact theorem, approximation and
  extension results. The height construction alone does not prove the noncompact theorem.

## Sources consulted

- https://people.math.osu.edu/davis.12/courses/6701/whitney36.pdf (journal scan, §2, Theorem 1 and
  following discussion, pp. 646–647)
