# Alternative version of Shapley’s theorem on closed coverings of a simplex

T. Ichiishi, *Alternative version of Shapley’s theorem on closed coverings of a simplex*,
Proceedings of the American Mathematical Society 104(3), 759–763 (1988).

Source: https://scispace.com/pdf/alternative-version-of-shapley-s-theorem-on-closed-coverings-46ewexh2ai.pdf — https://scispace.com/pdf/alternative-version-of-shapley-s-theorem-on-closed-coverings-46ewexh2ai.pdf

Formalized in this collection; the authors of the paper were not involved.

A dual face-covering condition gives an intersecting balanced family of coalitions. The alternative
version of Shapley’s theorem on p. 760, in two equivalent conventions.

Formalization: ColorfulKomiya, paper package 1710.07722.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Alternative version, p. 760 | `ColorfulKomiya.ichiishi_dual_kkms` | proved | For every nonempty T the face Δ_T is covered by sets indexed by nonempty S containing N ∖ T. A subfamily with common point has m_N in the convex hull of its barycenters. |
| Balance in incidence coordinates, pp. 759–760 | `ColorfulKomiya.dual_closed_kkms_balanced_subfamily` | proved | On at most k + 1 coalitions the positive weights of coalitions containing any one player sum to one. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `ColorfulKomiya.ichiishi_dual_kkms` | [Lean file](../../papers/1710.07722/ColorfulKomiya/DualCoalitions.lean) | [Audit](../../papers/1710.07722/Audit.lean) |
| `ColorfulKomiya.dual_closed_kkms_balanced_subfamily` | [Lean file](../../papers/1710.07722/ColorfulKomiya/DualCoalitions.lean) | [Audit](../../papers/1710.07722/Audit.lean) |

## Differences from the paper

The full face T = N is included and gives the covering condition. Lean uses the standard k-simplex
with k + 1 players. A convex coefficient λ_S on m_S gives incidence weight (k + 1)λ_S / |S|.
Discarding zero weights gives positivity. The printed conclusion contains no explicit cardinality
bound.


## Not formalized

- The game-theoretic applications and the separate proof of equivalence.

## Sources consulted

- https://scispace.com/pdf/alternative-version-of-shapley-s-theorem-on-closed-coverings-46ewexh2ai.pdf
  (pp. 759–760, definition of balanced families, alternative theorem and equivalence argument)
