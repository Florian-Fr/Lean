# A short proof of w₁ⁿ(Hom(C_{2r+1}, K_{n+2})) = 0 for all n and a graph colouring theorem by Babson and Kozlov

Carsten Schultz, *A short proof of w₁ⁿ(Hom(C_{2r+1}, K_{n+2})) = 0 for all n and a graph colouring
theorem by Babson and Kozlov*, arXiv (2005).

Source: arXiv:math/0507346 — https://arxiv.org/abs/math/0507346

Formalized in this collection; the authors of the paper were not involved.

The n-th power of the first Stiefel–Whitney class of the space of homomorphisms from an odd cycle to
the complete graph with n + 2 vertices is zero. This gives a lower bound for chromatic numbers.
Theorems 1.1, 1.3 and 1.4.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.3 | `TopComb.HomComplex.w₁Power_oddCycleReflection_completeGraph` | proved | For r ≥ 1 and n ≥ 0 the n-th power of the first Stiefel–Whitney class of Hom(C_{2r+1}, K_{n+2}) is zero, for the action given by a reflection of the cycle. |
| Theorem 1.4 | `TopComb.HomComplex.not_colorable_of_w₁Power_oddCycleReflection_ne_zero` | proved | If the n-th power of the class of Hom(C_{2r+1}, G) is not zero, then G has no colouring with n + 2 colours. |
| Theorem 1.1 | `TopComb.HomComplex.not_colorable_of_connGE_oddCycle` | proved | If Hom(C_{2r+1}, G) is (n - 1)-connected, then G has no colouring with n + 2 colours. |
| Comparison of heights | `TopComb.HomComplex.ht_oddCycle_add_one_le` | proved | The inequality between the heights of the complexes for an odd cycle and for an edge. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.HomComplex.w₁Power_oddCycleReflection_completeGraph` | [Lean file](../../lib/TopComb/Index/HomOddCycleColoring.lean) | [Audit](../../lib/Audit/HomOddCycleColoring.lean) |
| `TopComb.HomComplex.not_colorable_of_w₁Power_oddCycleReflection_ne_zero` | [Lean file](../../lib/TopComb/Index/HomOddCycleColoring.lean) | [Audit](../../lib/Audit/HomOddCycleColoring.lean) |
| `TopComb.HomComplex.not_colorable_of_connGE_oddCycle` | [Lean file](../../lib/TopComb/Index/HomOddCycleColoring.lean) | [Audit](../../lib/Audit/HomOddCycleColoring.lean) |
| `TopComb.HomComplex.ht_oddCycle_add_one_le` | [Lean file](../../lib/TopComb/Index/HomOddCycle.lean) | [Audit](../../lib/Audit/HomOddCycleColoring.lean) |

## Differences from the paper

The proof compares the heights of the complexes for the cycle and for an edge, in place of an
equivariant map to a pair of products of spheres.

The graph G is finite.


## Not formalized

- Theorem 1.2 of L. Lovász, which is quoted.
- The spaces X_{r,n} and the equivariant map to them.

## Sources consulted

- arXiv:math/0507346v4 (full text)
