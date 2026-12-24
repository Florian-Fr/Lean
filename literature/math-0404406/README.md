# On the number of Tverberg partitions in the prime power case

Stephan Hell, *On the number of Tverberg partitions in the prime power case*, European Journal of
Combinatorics 28, 347–355 (2007).

Source: arXiv:math/0404406 — https://arxiv.org/abs/math/0404406

Formalized in this collection; the authors of the paper were not involved.

A lower bound for the number of Tverberg partitions when the number of parts is a prime power.
Theorem 2, the lower bound for continuous maps.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2 | `TopComb.HellCounting.many_tverberg_partitions` | proved | For q = p^r with p prime and r ≥ 1, N = (d+1)(q−1) and a continuous map from the N-simplex to ℝ^d, there are at least (1/(q−1)!)·(q/(r+1))^⌈N/2⌉ sets of q disjoint nonempty faces whose images have a common point. |
| Theorem 2, partitions of all vertices | `TopComb.HellCounting.many_covering_tverberg_partitions` | proved | The same lower bound for the sets of q faces that together contain all vertices of the simplex. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.HellCounting.many_tverberg_partitions` | [Lean file](../../lib/TopComb/Tverberg/HellCounting.lean) | [Audit](../../lib/Audit/HellCounting.lean) |
| `TopComb.HellCounting.many_covering_tverberg_partitions` | [Lean file](../../lib/TopComb/Tverberg/HellCounting.lean) | [Audit](../../lib/Audit/HellCounting.lean) |

## Differences from the paper

The exponent ⌈N/2⌉ is written as the integer part of (N+1)/2, and d = 0 is allowed.

The Lean proof restricts the pairs of rows to translates of the origin and the standard basis of
(ℤ/p)^r and counts these translates. Volovikov’s lemma is used in the form for representations
without nonzero fixed vectors.


## Not formalized

- Theorem 7 on the number of splittings of generic necklaces, and the discussion of winding
  partitions.

## Sources consulted

- https://arxiv.org/abs/math/0404406v1 (Theorem 2 and its proof in Section 3; Theorem 7)
