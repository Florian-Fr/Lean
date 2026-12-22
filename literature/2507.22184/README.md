# A topological proof of Ky Fan's covering lemma

Bogdan Chornomaz, *A topological proof of Ky Fan's covering lemma*, arXiv preprint (v1, 29 July
2025).

Source: arXiv:2507.22184 — https://arxiv.org/abs/2507.22184

Formalized in this collection; the authors of the paper were not involved.

A Borsuk–Ulam proof of Ky Fan's covering lemma, and its generalization to alternating patterns that
are monotone in several linear orders, with a sharpness construction. Theorems 2 and 3 (lower
bounds) and Proposition 1 (the lexicographic construction).

Formalization: Paper package 2509.07247 (FanCovering, “Beyond the paper”); the printed lower bound
and construction are credited to the paper, and the exact value is a result proved here.

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorems 2 and 3 | `FanCovering.SeveralOrders.closed_cover` | proved | For a finite closed antipode-free cover of Sⁿ and d ≥ 1 linear orders (Lean's d counts the orders after the first), some point carries an alternating pattern of distinct indices, monotone in every order, of length L with L^q ≥ n+2, q = 2^{d−1}. This implies the printed bound L ≥ ((n+1)/2)^{1/q}. |
| Proposition 1 (sharpness construction) | `FanCovering.SeveralOrders.exists_short_orders` | proved | For at most h^q indices there are orders in which every sequence that is monotone in all of them has length at most h (the lexicographic construction). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `FanCovering.SeveralOrders.closed_cover` | [Lean file](../../papers/2509.07247/FanCovering/SeveralOrders.lean) | [Audit](../../papers/2509.07247/Audit.lean) |
| `FanCovering.SeveralOrders.exists_short_orders` | [Lean file](../../papers/2509.07247/FanCovering/SeveralOrdersSharp.lean) | [Audit](../../papers/2509.07247/Audit.lean) |

## Differences from the paper

Credit: the paper's printed lower bound ((n+1)/2)^{1/q} (Theorem 3) and the construction of
Proposition 1 are credited to the paper. The Lean lower bound n+2 ≤ L^q is sharper; together with
the construction it gives the exact guaranteed length ⌈(n+2)^{1/q}⌉
(FanCovering.SeveralOrders.closed_cover_iff), proved here and not in the paper.

For the weaker hypothesis that the sets and their antipodes cover the sphere (footnote 4 of the
paper, with no bound there), FanCovering.SeveralOrders.signed_cover and signed_cover_iff give the
exact length ⌈(n+1)^{1/q}⌉; this is proved here.

Orders are rank permutations; the first order is taken increasing (a sequence can be reversed), the
others in either direction, and alternation may start with either sign. Families are indexed, so
repeated sets are allowed.

The lower bound replaces the paper's map to a poset complex (which loses a factor 2 through
Jaworowski's bound) by a single Borsuk–Ulam application to the levels of a count function; the
vectors of lengths and the lexicographic construction are the paper's.


## Not formalized

- The paper's remark on the product of the directional maxima at a single point is not stated.

## Sources consulted

- https://arxiv.org/abs/2507.22184v1 (TeX of v1, the only version: Theorems 2 and 3, Proposition 1,
  footnote 4; read on 2026-12-21)
