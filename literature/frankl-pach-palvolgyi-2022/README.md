# Exchange properties of finite set-systems

P. Frankl, J. Pach, D. Pálvölgyi, *Exchange properties of finite set-systems*, SIAM Journal on
Discrete Mathematics 36(3), 2073–2081 (2022).

Source: arXiv:2103.14358 — https://arxiv.org/abs/2103.14358

Formalized in this collection; the authors of the paper were not involved.

Bounds for the size and the rank of atomic families of finite sets with exchange properties.
Theorems 1, 2 and 3 and the upper bound (3).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 (i) | `TopComb.exp_le_card_of_weakExchange` | proved | A family of subsets of an n-set with the weak exchange property has at least exp((2√2/e)√n − 2) members. The constant 2√2/e is larger than the printed 2e^{−1/√2}. |
| Theorem 1 (i), printed constant | `TopComb.exp_le_card_of_weakExchange'` | proved | At least exp(2e^{−1/√2}√n − 2) members. |
| Theorem 1 (ii) | `TopComb.exists_mem_card_eq_round_sqrt` | proved | For n ≥ 1 there is a member with exactly ⌊√(2n)⌉ elements. |
| Theorem 1 (ii), sharpness | `TopComb.exists_exchange_card_le_round_sqrt` | proved | For every n ≥ 1 there is an atomic downward closed family with the exchange property whose members have at most ⌊√(2n)⌉ elements. |
| Bound (3) | `TopComb.eventually_exists_swapExchange_card_le` | proved | For ε > 0 and large n there is an atomic downward closed family with the exchange property of Adiprasito, Avvakumov and Karasev with at most 2^{(1+ε)√(2n log₂ n)} members. |
| Construction for (3), finite form | `TopComb.exists_swapExchange_card_le` | proved | For n ≤ ts, t ≥ 1, there is such a family with at most t 2^s (s + 1)^{t−1} members. |
| Theorem 2 | `TopComb.eventually_rpow_le_card_of_strongExchange` | proved | For ε > 0 and large n every family with the strong exchange property has at least n^{(1/√2 − ε)√n} members. The printed bound is 2^{(1/2+o(1))√n log n}. |
| Theorem 3 | `TopComb.eventually_exists_strongExchange_card_le` | proved | For ε > 0 and large n there is an atomic downward closed family with the strong exchange property for \|A\| ≤ \|B\|, with members of at most (1 + ε)n/log₂ n elements and at most 2^{(1+ε) n log₂log₂ n/log₂ n} members. The printed constants are 2 + o(1). |
| Theorem 3, finite form | `TopComb.exists_strongExchange_card_le` | proved | For n ≤ tk, k ≥ 2, the members have at most t + 2^{k−2} elements. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exp_le_card_of_weakExchange` | [Lean file](../../lib/TopComb/Combinatorics/ExchangeFamily.lean) | [Audit](../../lib/Audit/ExchangeFamily.lean) |
| `TopComb.exp_le_card_of_weakExchange'` | [Lean file](../../lib/TopComb/Combinatorics/ExchangeFamily.lean) | [Audit](../../lib/Audit/ExchangeFamily.lean) |
| `TopComb.exists_mem_card_eq_round_sqrt` | [Lean file](../../lib/TopComb/Combinatorics/ExchangeFamily.lean) | [Audit](../../lib/Audit/ExchangeFamily.lean) |
| `TopComb.exists_exchange_card_le_round_sqrt` | [Lean file](../../lib/TopComb/Combinatorics/ExchangeFamilyConstruction.lean) | [Audit](../../lib/Audit/ExchangeFamily.lean) |
| `TopComb.eventually_exists_swapExchange_card_le` | [Lean file](../../lib/TopComb/Combinatorics/ExchangeFamilyUpper.lean) | [Audit](../../lib/Audit/ExchangeFamily.lean) |
| `TopComb.exists_swapExchange_card_le` | [Lean file](../../lib/TopComb/Combinatorics/ExchangeFamilyConstruction.lean) | [Audit](../../lib/Audit/ExchangeFamily.lean) |
| `TopComb.eventually_rpow_le_card_of_strongExchange` | [Lean file](../../lib/TopComb/Combinatorics/ExchangeFamily.lean) | [Audit](../../lib/Audit/ExchangeFamily.lean) |
| `TopComb.eventually_exists_strongExchange_card_le` | [Lean file](../../lib/TopComb/Combinatorics/ExchangeFamilyUpper.lean) | [Audit](../../lib/Audit/ExchangeFamily.lean) |
| `TopComb.exists_strongExchange_card_le` | [Lean file](../../lib/TopComb/Combinatorics/ExchangeFamilyConstruction.lean) | [Audit](../../lib/Audit/ExchangeFamily.lean) |

## Differences from the paper

The exchange property is stated for nonempty members, since for A = B = ∅ no element can be
exchanged.

For Theorem 3 the Lean proof counts directly, where the paper considers a maximal counterexample.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- https://arxiv.org/abs/2103.14358 (v3, full text)
