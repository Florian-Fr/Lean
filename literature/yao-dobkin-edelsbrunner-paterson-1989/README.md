# Partitioning space for range queries

F. F. Yao, D. P. Dobkin, H. Edelsbrunner, M. S. Paterson, *Partitioning space for range queries*,
SIAM Journal on Computing 18(2), 371–384 (1989).

Source: doi:10.1137/0218025 — https://pub.ista.ac.at/~edels/Papers/1989-08-PartitioningSpace.pdf

Formalized in this collection; the authors of the paper were not involved.

Three planes give an upper bound of one eighth of the points in each open octant. The count in
Theorem 1, p. 377, with the open-region convention of p. 373.

Formalization: GHRTopology, paper package 1502.02975.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, p. 377, sign counts | `GHRTopology.discrete_octants` | proved-weaker | For every labeled n-tuple in ℝ³, three affine planes with nonzero normals realize each strict sign pattern at most ⌊n/8⌋ times. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `GHRTopology.discrete_octants` | [Lean file](../../papers/1502.02975/GHRTopology/DiscreteOctants.lean) | [Audit](../../papers/1502.02975/Audit.lean) |

## Differences from the paper

The definition on p. 373 and Theorem 1 speak of eight open octants. A point on any plane is omitted
from all strict sign counts. Lean allows repeated points and does not require independent normals, a
common vertex or eight nonempty geometric regions. Thus it records the count, without certifying the
geometry of the arrangement.

The normal prescription on pp. 377–379 is a separate assertion. It is not part of the mapped
conclusion.


## Not formalized

- The stronger plane constraints, Theorem 1′ on masses, the algorithm and the range-query bounds.

## Sources consulted

- https://pub.ista.ac.at/~edels/Papers/1989-08-PartitioningSpace.pdf (author scan, pp. 373, 377–379,
  definition in §1, Theorems 1 and 1′ and Corollary 1)
