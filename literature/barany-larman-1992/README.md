# A colored version of Tverberg’s theorem

I. Bárány, D. G. Larman, *A colored version of Tverberg’s theorem*, Journal of the London
Mathematical Society (2) 45, 314–320 (1992).

Source: https://www.renyi.hu/~barany/cikkek/47.pdf — https://www.renyi.hu/~barany/cikkek/47.pdf

Formalized in this collection; the authors of the paper were not involved.

The colored Tverberg problem asks for disjoint multicolored simplices with a common point. Parts (i)
and (iii) and a restricted range of (ii) in the theorem on p. 315.

Formalization: TverbergConstraints, paper package 1401.0690.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem (i), p. 315 | `TverbergConstraints.barany_larman_line` | proved | For every positive r, r disjoint red-blue segments with a common point exist if each color has at least r points. |
| Theorem (ii), p. 315, r + 1 prime | `TverbergConstraints.complete_transversals_of_succ_prime` | proved-weaker | At d = 2 this gives r disjoint rainbow triangles meeting in a point when r + 1 is prime. |
| Theorem (iii), p. 315 | `TverbergConstraints.barany_larman_two` | proved | For r = 2 and every positive d, two disjoint complete transversals have intersecting convex hulls. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TverbergConstraints.barany_larman_line` | [Lean file](../../papers/1401.0690/TverbergConstraints/CompleteTransversals.lean) | [Audit](../../papers/1401.0690/Audit.lean) |
| `TverbergConstraints.complete_transversals_of_succ_prime` | [Lean file](../../papers/1401.0690/TverbergConstraints/CompleteTransversals.lean) | [Audit](../../papers/1401.0690/Audit.lean) |
| `TverbergConstraints.barany_larman_two` | [Lean file](../../papers/1401.0690/TverbergConstraints/CompleteTransversals.lean) | [Audit](../../papers/1401.0690/Audit.lean) |

## Differences from the paper

The authors count all points, so the three printed values are 2r, 3r and 2(d + 1). Lean states the
existence assertions in terms of the minimum color-class size. The total counts follow by summing
over the d + 1 colors. A labeling permits coincident positions in Lean. The paper takes distinct
points and permits degenerate simplices.

The prime-successor result works in general dimension and uses the later colored Tverberg theorem.
For (ii) only its planar specialization is compared here. Part (iii) is obtained as the case r = 2
of the same result.


## Not formalized

- Part (ii) for arbitrary r and the applications.

## Sources consulted

- https://www.renyi.hu/~barany/cikkek/47.pdf (definition p. 314 and unnumbered Theorem p. 315)
