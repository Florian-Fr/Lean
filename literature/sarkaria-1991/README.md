# A Generalized van Kampen-Flores Theorem

K. S. Sarkaria, *A Generalized van Kampen-Flores Theorem*, Proceedings of the American Mathematical
Society 111(2), 559–565 (1991).

Source: doi:10.2307/2048349 — https://doi.org/10.2307/2048349

Formalized in this collection; the authors of the paper were not involved.

Prime-multiplicity generalizations of the van Kampen–Flores intersection theorem. Theorem 3.1 for j
= 2 and maps defined on the whole simplex, at the threshold dimension and in two specializations.

Formalization: TopComb; AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.1, p. 563, j = 2 | `TopComb.van_kampen_flores_general` | proved-weaker | Prime-power r and (r−1)d≤rk; for continuous map Δ_{(r−1)(d+2)}→R^d there are r pairwise disjoint faces of dimension at most k with common image. |
| Theorem 3.1, j = 2 and target dimension divisible by the multiplicity | `TopComb.van_kampen_flores` | proved-weaker | When d=kr, gives r pairwise disjoint faces each of dimension ≤k(r−1), with common image, for prime-power r. |
| Theorem 3.1, same specialization on larger simplices | `TverbergCounterexamples.volovikov_sarkaria` | proved-weaker | For r a prime power and any N ≥ (r−1)(rk+2), every map Δ_N → ℝ^{rk} continuous on the simplex has r pairwise disjoint faces of dimension at most (r−1)k whose images meet. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.van_kampen_flores_general` | [Lean file](../../lib/TopComb/Tverberg/VanKampenFlores.lean) | [Audit](../../lib/Audit/TverbergNumbers.lean) |
| `TopComb.van_kampen_flores` | [Lean file](../../lib/TopComb/Tverberg/Tverberg.lean) | [Audit](../../lib/Audit/Tverberg.lean) |
| `TverbergCounterexamples.volovikov_sarkaria` | [Lean file](../../papers/1502.00947/TverbergCounterexamples/Background.lean) | [Audit](../../papers/1502.00947/Audit.lean) |

## Differences from the paper

In the notation of p. 563 the multiplicity k is prime, 2 ≤ j ≤ k, and a map from the s-skeleton of
the n-simplex to ℝˡ has k intersecting images of j-wise disjoint faces if n ≥ (l + 2)(k − 1)/(j − 1)
and s ≥ l(k − 1)/k. At j = 2 the printed thresholds are precisely N ≥ (d + 2)(r − 1) and rk ≥ d(r −
1) in Lean notation.

Lean takes a map on the entire simplex. A Euclidean-valued map on the skeleton extends
coordinatewise by Tietze. For larger N one restricts to a threshold face. Neither reduction is part
of the first declaration. The third declaration accepts every larger N in the divisible case.

The Lean proofs use the constraint method and cover prime powers. Only prime multiplicities are
attributed to Sarkaria. See also Volovikov, On the van Kampen–Flores theorem, Theorem 1.


## Not formalized

- The j > 2 cases, the general continuous map on a skeleton as input and the other applications of
  the generalized Borsuk–Ulam theorem.

## Sources consulted

- https://kssarkaria.org/docs/A%20Generalized%20Van%20Kampen-Flores%20Theorem.pdf (author scan, pp.
  559, 562–563, §§1.1, 2.4 and Theorem 3.1)
