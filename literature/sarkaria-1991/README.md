# A Generalized van Kampen-Flores Theorem

K. S. Sarkaria, *A Generalized van Kampen-Flores Theorem*, Proceedings of the American Mathematical
Society 111(2), 559–565 (1991).

Source: doi:10.2307/2048349 — https://doi.org/10.2307/2048349

Formalized in this collection; the authors of the paper were not involved.

Prime-multiplicity generalizations of the van Kampen–Flores theorem for skeleta of simplices and
j-wise disjoint faces. Theorem 1.3 in both cases (a) and (b), Theorem 1.5 (the theorem of the
abstract) and 1.4, for maps on the skeleton and prime-power multiplicity.

Formalization: TopComb; AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.3, p. 560 | `TopComb.sarkaria_theorem` | proved | For 1 ≤ s and either (a) n = s − 1 and (n+1)(j−1) > (l+1)(p−1), or (b) n > s − 1 and (m+1)(p−1) + ps ≥ (n+1)(j−1) > (l+m+2)(p−1) for some m ≥ 0, every continuous map of the (s−1)-skeleton of the n-simplex to ℝˡ has p faces of dimension at most s − 1, any j of them without a common vertex, whose images meet. The printed conditions are kept; the multiplicity may be a prime power. |
| Theorem 1.5 and the theorem of the abstract, pp. 559–560 | `TopComb.sarkaria_van_kampen_flores` | proved | For l(p−1) ≤ p(s−1), every continuous map of the (s−1)-skeleton of the (ps+p−2)-simplex to ℝˡ has p pairwise disjoint faces of dimension at most s − 1 with intersecting images; prime powers p. |
| Theorem 1.3, in a form without the auxiliary integer m | `TopComb.sarkaria_jWise` | proved | If (N+1)(j−1) > (d+2)(r−1) and rs ≥ d(r−1), every continuous map of the s-skeleton of the N-simplex to ℝᵈ has r faces, j-wise disjoint, with intersecting images. |
| 1.4 (Bárány–Shlosman–Szűcs) for j-wise disjoint faces | `TopComb.topological_tverberg_jWise` | proved | Theorem 1.3 (a) for maps on the whole simplex, prime powers r. |
| Theorem 1.5, p. 560, for maps on the whole simplex, with r and k independent of N | `TopComb.van_kampen_flores_general` | proved-weaker | Prime-power r and (r−1)d≤rk; for continuous map Δ_{(r−1)(d+2)}→R^d there are r pairwise disjoint faces of dimension at most k with common image. |
| Theorem 1.5, target dimension divisible by the multiplicity | `TopComb.van_kampen_flores` | proved-weaker | When d=kr, gives r pairwise disjoint faces each of dimension ≤k(r−1), with common image, for prime-power r. |
| Theorem 1.5, the same specialization on larger simplices | `TverbergCounterexamples.volovikov_sarkaria` | proved-weaker | For r a prime power and any N ≥ (r−1)(rk+2), every map Δ_N → ℝ^{rk} continuous on the simplex has r pairwise disjoint faces of dimension at most (r−1)k whose images meet. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.sarkaria_theorem` | [Lean file](../../lib/TopComb/Tverberg/JWiseVanKampenFlores.lean) | [Audit](../../lib/Audit/JWiseVanKampenFlores.lean) |
| `TopComb.sarkaria_van_kampen_flores` | [Lean file](../../lib/TopComb/Tverberg/JWiseVanKampenFlores.lean) | [Audit](../../lib/Audit/JWiseVanKampenFlores.lean) |
| `TopComb.sarkaria_jWise` | [Lean file](../../lib/TopComb/Tverberg/JWiseVanKampenFlores.lean) | [Audit](../../lib/Audit/JWiseVanKampenFlores.lean) |
| `TopComb.topological_tverberg_jWise` | [Lean file](../../lib/TopComb/Tverberg/JWiseVanKampenFlores.lean) | [Audit](../../lib/Audit/JWiseVanKampenFlores.lean) |
| `TopComb.van_kampen_flores_general` | [Lean file](../../lib/TopComb/Tverberg/VanKampenFlores.lean) | [Audit](../../lib/Audit/TverbergNumbers.lean) |
| `TopComb.van_kampen_flores` | [Lean file](../../lib/TopComb/Tverberg/Tverberg.lean) | [Audit](../../lib/Audit/Tverberg.lean) |
| `TverbergCounterexamples.volovikov_sarkaria` | [Lean file](../../papers/1502.00947/TverbergCounterexamples/Background.lean) | [Audit](../../papers/1502.00947/Audit.lean) |

## Differences from the paper

The paper has a prime multiplicity p; Lean allows prime powers. Only prime multiplicities are
attributed to Sarkaria. See also Volovikov, On the van Kampen–Flores theorem, Theorem 1.

A j-wise disjoint tuple of faces is a family σ₁, …, σ_r of nonempty vertex sets such that any j of
them, with different indices, have empty intersection, as in the paper.

The proof reduces the j-wise disjoint case to pairwise disjoint faces by a simplicial map that
identifies blocks of j − 1 vertices; the paper uses the j-wise deleted join and a coloring of faces.

The labels follow the printed paper: the theorem is numbered 1.3 there and its specialization 1.5.


## Not formalized

- The remark after 1.5 that ps + p − 2 is best possible, the remark on q-fold points for nonprime q,
  and the remarks in 3.5 on joins and on k-disjoint tuples of images.

## Sources consulted

- https://kssarkaria.org/docs/A%20Generalized%20Van%20Kampen-Flores%20Theorem.pdf (scan of the
  printed paper, pp. 559–564: abstract, 1.1–1.5, 2.2, 3.4, 3.5)
