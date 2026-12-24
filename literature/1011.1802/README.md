# A topological central point theorem

Roman N. Karasev, *A topological central point theorem*, Topology and its Applications 159(3),
864–868 (2012).

Source: arXiv:1011.1802 — https://arxiv.org/abs/1011.1802

Formalized in this collection; the authors of the paper were not involved.

A common point of the images of all faces of a fixed dimension under a map of a simplex to a
finite-dimensional space. Theorem 1.1, the central point theorem for finite-dimensional targets.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.topological_central_point` | proved | For m = (d+1)(r−1) and a continuous map of the m-simplex to a paracompact Hausdorff space of covering dimension at most d, the images of all faces of dimension d(r−1) have a common point. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.topological_central_point` | [Lean file](../../lib/TopComb/Dimension/CentralPoint.lean) | [Audit](../../lib/Audit/CentralPoint.lean) |

## Differences from the paper

The target is a paracompact Hausdorff space of covering dimension at most d; in the paper it is a
d-dimensional metric space.

The map is given on the ambient coordinate space and is continuous on the simplex.

The paper uses the homological index of ℤ/2-spaces. The Lean proof uses a partition of unity whose
supports have order at most d+1 and the Borsuk–Ulam theorem, with the same squaring map from the
sphere to the simplex.


## Not formalized

- Theorems 5.1 and 5.2 on Tverberg type theorems for maps to finite-dimensional spaces, and Section
  6 with Theorem 6.2 on the Alexandrov width.

## Sources consulted

- https://arxiv.org/abs/1011.1802 (Theorem 1.1 and Sections 3–6)
