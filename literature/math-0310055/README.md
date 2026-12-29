# Group actions on posets

Eric Babson, Dmitry N. Kozlov, *Group actions on posets*, Journal of Algebra 285 (2005), no. 2,
439–450.

Source: arXiv:math/0310055 — https://arxiv.org/abs/math/0310055

Formalized in this collection; the authors of the paper were not involved.

The quotient of a poset by a group action is defined as a colimit in the category of categories. The
paper gives conditions under which this quotient commutes with the nerve, and conditions under which
it is again a poset. All results of Section 3 (Propositions 3.1, 3.3, 3.6, 3.8 and 3.11–3.14,
Theorem 3.4) and Propositions 4.1, 4.2 and 4.4.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.4 | `TopComb.AcyclicCat.conditionC1At_iff_injective` | proved | For every t ≥ 2, Condition (C_t) holds if and only if the canonical map from Δ(K)/G to Δ(K/G) is injective on the simplices of dimension at most t. |
| Theorem 3.4, last clause | `TopComb.AcyclicCat.isIso_quotientNerveMap_iff_conditionC1` | proved | The canonical map from Δ(K)/G to Δ(K/G) is an isomorphism if and only if Condition (C_t) holds for all t ≥ 2. |
| Proposition 3.1 | `TopComb.AcyclicCat.quotientNerveMap_surjective` | proved | The canonical map from Δ(K)/G to Δ(K/G) is surjective. |
| Proposition 3.3 | `TopComb.AcyclicCat.conditionR_iff_injective_of_le_one` | proved | Condition (R) holds if and only if the canonical map is injective on the 1-skeleton. |
| Proposition 3.6 | `TopComb.AcyclicCat.ConditionSt.conditionC1` | proved | Condition (S) implies Condition (C). |
| Proposition 3.12 | `TopComb.AcyclicCat.isAcyclicCat_quotientCat_iff` | proved | The quotient of a loopfree category is loopfree if and only if the action is horizontal. |
| Proposition 3.13 | `TopComb.AcyclicCat.conditionSR_iff_isAcyclicCat` | proved | For a loopfree category, Condition (SR) holds if and only if the action is regular and the quotient is a poset. |
| Proposition 3.14 | `TopComb.AcyclicCat.conditionSt_dual_bdAction` | proved | The action on the barycentric subdivision satisfies Condition (S). |
| Proposition 4.1 | `TopComb.AcyclicCat.finrank_homology_nerve_quotientCat` | proved | Under Condition (C), the Betti numbers of Δ(K/G) are the multiplicities of the trivial character in the homology of Δ(K). |
| Proposition 4.2 | `TopComb.AcyclicCat.card_mul_trispEulerChar_orbitSSet_nerve` | proved | For a finite loopfree category, \|G\| times the Euler characteristic of Δ(K)/G is the sum of the Euler characteristics of the fixed subcategories. |
| Proposition 4.4 | `TopComb.AcyclicCat.card_mul_nerveMoebius_quotientCat` | proved | Under Condition (C), \|G\| times the Möbius function of K/G is the sum of the Möbius functions of the fixed subcategories. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.AcyclicCat.conditionC1At_iff_injective` | [Lean file](../../lib/TopComb/AcyclicCat/NerveQuotient.lean) | [Audit](../../lib/Audit/NerveQuotient.lean) |
| `TopComb.AcyclicCat.isIso_quotientNerveMap_iff_conditionC1` | [Lean file](../../lib/TopComb/AcyclicCat/NerveQuotient.lean) | [Audit](../../lib/Audit/NerveQuotient.lean) |
| `TopComb.AcyclicCat.quotientNerveMap_surjective` | [Lean file](../../lib/TopComb/AcyclicCat/QuotientConditions.lean) | [Audit](../../lib/Audit/NerveQuotient.lean) |
| `TopComb.AcyclicCat.conditionR_iff_injective_of_le_one` | [Lean file](../../lib/TopComb/AcyclicCat/QuotientConditions.lean) | [Audit](../../lib/Audit/NerveQuotient.lean) |
| `TopComb.AcyclicCat.ConditionSt.conditionC1` | [Lean file](../../lib/TopComb/AcyclicCat/QuotientConditions.lean) | [Audit](../../lib/Audit/NerveQuotient.lean) |
| `TopComb.AcyclicCat.isAcyclicCat_quotientCat_iff` | [Lean file](../../lib/TopComb/AcyclicCat/QuotientDefs.lean) | [Audit](../../lib/Audit/NerveQuotient.lean) |
| `TopComb.AcyclicCat.conditionSR_iff_isAcyclicCat` | [Lean file](../../lib/TopComb/AcyclicCat/NerveQuotient.lean) | [Audit](../../lib/Audit/NerveQuotient.lean) |
| `TopComb.AcyclicCat.conditionSt_dual_bdAction` | [Lean file](../../lib/TopComb/AcyclicCat/NerveQuotient.lean) | [Audit](../../lib/Audit/NerveQuotient.lean) |
| `TopComb.AcyclicCat.finrank_homology_nerve_quotientCat` | [Lean file](../../lib/TopComb/AcyclicCat/NerveQuotient.lean) | [Audit](../../lib/Audit/NerveQuotient.lean) |
| `TopComb.AcyclicCat.card_mul_trispEulerChar_orbitSSet_nerve` | [Lean file](../../lib/TopComb/AcyclicCat/NerveQuotient.lean) | [Audit](../../lib/Audit/NerveQuotient.lean) |
| `TopComb.AcyclicCat.card_mul_nerveMoebius_quotientCat` | [Lean file](../../lib/TopComb/AcyclicCat/NerveQuotient.lean) | [Audit](../../lib/Audit/NerveQuotient.lean) |

## Differences from the paper

Propositions 4.1 and 4.2 are proved with a transfer map and with a count of fixed simplices; the
paper cites theorems of P. E. Conner on group actions for this step.

Proposition 4.1 is proved over every field in which the order of the group is invertible.

Horizontal actions are described by the condition that no arrow connects two different objects of an
orbit.

In Example 3.5 the order sum of n ≥ 3 copies of the two-element antichain satisfies Condition (C_t)
if and only if t ≤ n − 2, so t + 2 copies are taken.


## Not formalized

- Proposition 4.5, the quotient analogue of the Goresky–MacPherson formula, which rests on formulas
  of S. Sundaram and V. Welker for the cohomology of complements of subspace arrangements.

## Sources consulted

- arXiv:math/0310055v1 (full text)
