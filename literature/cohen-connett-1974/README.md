# A coincidence theorem related to the Borsuk-Ulam theorem

F. Cohen, J. E. Connett, *A coincidence theorem related to the Borsuk-Ulam theorem*, Proceedings of
the American Mathematical Society 44(1), 218–220 (1974).

Source: doi:10.1090/S0002-9939-1974-0331374-2 — https://www.academia.edu/73963919/A_coincidence_theorem_related_to_the_Borsuk_Ulam_theorem

Formalized in this collection; the authors of the paper were not involved.

A sufficiently connected cyclic space forces a pair of equal values in one orbit. Theorem 1 for
cyclic groups and its version for arbitrary nontrivial finite groups.

Formalization: TopComb, orbit coincidence library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, p. 218, prime-order reduction | `TopComb.OrbitCoincidence.cohen_connett_theorem_1` | proved | For a cyclic group of prime order p and an (n − 1)(p − 1)-connected source, a continuous map to ℝⁿ agrees at x and g·x for some g ≠ 0. |
| Theorem 1, cyclic specialization of a generalization | `TopComb.OrbitCoincidence.exists_coincidence` | proved | The same conclusion holds for every nontrivial finite group, with its order in place of p. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.OrbitCoincidence.cohen_connett_theorem_1` | [Lean file](../../lib/TopComb/Index/OrbitCoincidence.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.OrbitCoincidence.exists_coincidence` | [Lean file](../../lib/TopComb/Index/OrbitCoincidence.lean) | [Audit](../../lib/Audit/Literature.lean) |

## Differences from the paper

The printed theorem assumes a free action on a Hausdorff space and n ≥ 2. The proof reduces to prime
p on p. 218. The hypothesis is homotopy connectivity, encoded by IsConnBelow with the index
increased by one. No paracompactness assumption is stated.

Lean drops freeness and Hausdorffness, and n is any natural number. Without freeness the two points
may coincide. The version for arbitrary nontrivial finite groups follows from the prime case by
passing to a subgroup of prime order. Lean proves it directly.


## Not formalized

- The configuration-space cohomology calculation of Lemma 2.

## Sources consulted

- https://www.academia.edu/73963919/A_coincidence_theorem_related_to_the_Borsuk_Ulam_theorem
  (journal text, p. 218, Theorem 1 and reduction to prime order, proof p. 219)
