# Collapsing along monotone poset maps

Dmitry N. Kozlov, *Collapsing along monotone poset maps*, International Journal of Mathematics and
Mathematical Sciences, Volume 2006.

Source: arXiv:math/0503416 — https://arxiv.org/abs/math/0503416

Formalized in this collection; the authors of the paper were not involved.

If an order-preserving map φ of a poset P moves every element to a comparable one, the order complex
of P collapses onto the order complex of every subset Q that contains the fixed points of φ. A
generalization of Crapo's closure theorem for the Möbius function follows. Theorem 3.1, Corollaries
3.2 and 3.4, Propositions 2.2 and 3.3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.1 | `TopComb.Nerve.neReducesTo_orderComplex_of_monotoneMap` | proved | The order complex of P NE-reduces to that of Q, if P ∖ Q is finite and each of its elements is comparable to finitely many elements. |
| Theorem 3.1, collapse | `TopComb.Nerve.collapsesTo_orderComplex_of_monotoneMap` | proved | The order complex of P collapses onto that of Q. |
| Corollary 3.2 | `TopComb.Nerve.neReducesTo_orderComplex_range` | proved | The case in which Q is the image of φ. |
| Abstract, increasing maps | `TopComb.Nerve.collapsesTo_orderComplex_range_of_le` | proved | For a finite poset and x ≤ φ(x) for all x, the order complex of P collapses onto that of φ(P). |
| Proposition 3.3 | `TopComb.Nerve.isNonevasive_join_of_monotoneMap` | proved | If φ moves x, the join of the order complexes of the elements below x and of the elements above x is nonevasive. |
| Proposition 3.3, below | `TopComb.Nerve.isNonevasive_Iio_of_lt` | proved | If φ(x) < x, the order complex of the elements below x is nonevasive. |
| Proposition 3.3, above | `TopComb.Nerve.isNonevasive_Ioi_of_lt` | proved | If φ(x) > x, the order complex of the elements above x is nonevasive. |
| Corollary 3.4, 0 fixed | `TopComb.sum_mu_iterate_eq_top` | proved | The sum of μ_P(0, z) over the elements z that are sent to 1 by the iterates of φ is μ_Q(0, 1). |
| Corollary 3.4, 0 not fixed | `TopComb.sum_mu_iterate_eq_zero` | proved | If 0 is not a fixed point, the sum vanishes. |
| Crapo's closure theorem | `TopComb.sum_mu_closure_eq` | proved | The sum of μ(0, z) over the elements z with closure q is the Möbius number of the poset of closed elements below q. |
| Proposition 2.2 | `TopComb.Nerve.existsUnique_increasing_comp_decreasing` | proved | A monotone map is the composition of an increasing and a decreasing map, in both orders, and each element is fixed by one of them; the two maps are unique. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Nerve.neReducesTo_orderComplex_of_monotoneMap` | [Lean file](../../lib/TopComb/Evasive/MonotoneMapCollapse.lean) | [Audit](../../lib/Audit/MonotoneMapCollapse.lean) |
| `TopComb.Nerve.collapsesTo_orderComplex_of_monotoneMap` | [Lean file](../../lib/TopComb/Evasive/MonotoneMapCollapse.lean) | [Audit](../../lib/Audit/MonotoneMapCollapse.lean) |
| `TopComb.Nerve.neReducesTo_orderComplex_range` | [Lean file](../../lib/TopComb/Evasive/MonotoneMapCollapse.lean) | [Audit](../../lib/Audit/MonotoneMapCollapse.lean) |
| `TopComb.Nerve.collapsesTo_orderComplex_range_of_le` | [Lean file](../../lib/TopComb/Evasive/MonotoneMapCollapse.lean) | [Audit](../../lib/Audit/MonotoneMapCollapse.lean) |
| `TopComb.Nerve.isNonevasive_join_of_monotoneMap` | [Lean file](../../lib/TopComb/Evasive/MonotoneMapCollapse.lean) | [Audit](../../lib/Audit/MonotoneMapCollapse.lean) |
| `TopComb.Nerve.isNonevasive_Iio_of_lt` | [Lean file](../../lib/TopComb/Evasive/MonotoneMapCollapse.lean) | [Audit](../../lib/Audit/MonotoneMapCollapse.lean) |
| `TopComb.Nerve.isNonevasive_Ioi_of_lt` | [Lean file](../../lib/TopComb/Evasive/MonotoneMapCollapse.lean) | [Audit](../../lib/Audit/MonotoneMapCollapse.lean) |
| `TopComb.sum_mu_iterate_eq_top` | [Lean file](../../lib/TopComb/PosetHomology/ClosureMoebius.lean) | [Audit](../../lib/Audit/MonotoneMapCollapse.lean) |
| `TopComb.sum_mu_iterate_eq_zero` | [Lean file](../../lib/TopComb/PosetHomology/ClosureMoebius.lean) | [Audit](../../lib/Audit/MonotoneMapCollapse.lean) |
| `TopComb.sum_mu_closure_eq` | [Lean file](../../lib/TopComb/PosetHomology/ClosureMoebius.lean) | [Audit](../../lib/Audit/MonotoneMapCollapse.lean) |
| `TopComb.Nerve.existsUnique_increasing_comp_decreasing` | [Lean file](../../lib/TopComb/Evasive/MonotoneMapCollapse.lean) | [Audit](../../lib/Audit/MonotoneMapCollapse.lean) |

## Differences from the paper

In Proposition 2.2 the condition φ = β ∘ α, which holds for the maps of the paper, is added; without
it the maps are not unique, as an example on a chain with two elements shows.

Corollary 3.4 is derived from Crapo's theorem for the closure operator φ^∞, applied to P and to Q,
in place of Euler characteristics.


## Not formalized

- The remarks and conjectures on NE-equivalence in Section 4.

## Sources consulted

- arXiv:math/0503416v3 (full text)
