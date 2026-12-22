# Vietoris-Rips complexes of metric spaces near a closed Riemannian manifold

J. Latschev, *Vietoris-Rips complexes of metric spaces near a closed Riemannian manifold*, Archiv
der Mathematik 77, 522–528 (2001).

Source: https://publish.illinois.edu/ymb/files/2019/06/Latschev-2001-Vietoris-Rips-complexes-of-metric-spaces-near-a-cl.pdf — https://publish.illinois.edu/ymb/files/2019/06/Latschev-2001-Vietoris-Rips-complexes-of-metric-spaces-near-a-cl.pdf

Formalized in this collection; the authors of the paper were not involved.

The open Vietoris–Rips complex of a sufficiently close metric space recovers the homotopy type of a
closed Riemannian manifold. The conclusion of Theorem 1.1 for ordinary geometric realization.

Formalization: MetricReconstruction, using metric reconstruction and the comparison with the
realization at the same scale.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1, p. 523 | `MetricReconstruction.open_realization_reconstruction_Ioc` | proved | There is R > 0 such that for every 0 < r ≤ R some η > 0 works for every metric Y at Gromov–Hausdorff distance < η. All edges have length < r. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `MetricReconstruction.open_realization_reconstruction_Ioc` | [Lean file](../../papers/1706.04876/MetricReconstruction/OpenReconstruction.lean) | [Audit](../../papers/1706.04876/Audit.lean) |

## Differences from the paper

The Lean manifold is compact, smooth and boundaryless with its Riemannian distance. No finiteness or
compactness hypothesis is imposed on Y. The distance is expressed through correspondences. The
inclusive upper endpoint concerns the choice of scale, independently of the strict edge convention.


## Not formalized

- The specific map T for subsets and the proof by crushing are outside this mapping.

## Sources consulted

- https://publish.illinois.edu/ymb/files/2019/06/Latschev-2001-Vietoris-Rips-complexes-of-metric-spaces-near-a-cl.pdf
  (definition p. 522 and Theorem 1.1, p. 523)
