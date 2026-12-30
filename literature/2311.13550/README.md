# Asymptotics of Redistricting the n × n Grid

Christopher Donnay, Matthew Kahle, *Asymptotics of Redistricting the n × n Grid*, arXiv (2023).

Source: arXiv:2311.13550 — https://arxiv.org/abs/2311.13550

Formalized in this collection; the authors of the paper were not involved.

A redistricting plan divides the n × n grid into n connected districts of n cells each. The paper
bounds the number of plans from below by about 1.41 to the power n² and from above by about 3.21 to
the power n². It follows from the lower bound that most plans are not compact: a random plan
separates at least a fixed positive fraction of the pairs of neighboring cells. Theorem 2 (lower
bound) and Theorem 4 (most plans are not compact).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2 | `TopComb.Redistricting.exists_tendsto_zero_pow_isBigO_card_plans` | proved | The number of redistricting plans of the n × n grid is at least a constant times (√2 + o(1))^(n²). |
| Theorem 2, constant one | `TopComb.Redistricting.exists_tendsto_zero_pow_le_card_plans` | proved | The lower bound holds with the constant 1 for all large n. |
| Theorem 2, explicit bound | `TopComb.Redistricting.lowerBase_pow_le_card_plans` | proved | For every n ≥ 34 the number of plans is at least b(n)^(n²) with an explicit number b(n). |
| Theorem 2, limit of the base | `TopComb.Redistricting.tendsto_lowerBase` | proved | The numbers b(n) converge to √2. |
| Theorem 2, count of a construction | `TopComb.Redistricting.centralBinom_pow_le_card_plans` | proved | If 4k < h, then the grids of side length 2h and 2h + 1 have at least C(2k, k)^(4(h − 1)) plans. |
| Theorem 4 | `TopComb.Redistricting.tendsto_card_compactPlans_div_card_plans` | proved | For 0 < ε < 0.08 the fraction of plans with at most εn² cut edges tends to zero. |
| Theorem 4, upper bound for compact plans | `TopComb.Redistricting.card_compactPlans_le` | proved | For ε ≤ 0.08 there are at most 1.4^(n²) plans with at most εn² cut edges, for every n. |
| Proof of Theorem 4, generating function | `TopComb.Redistricting.sum_pow_cutScore_le` | proved | For z ≥ 0 the sum of z^cut(P) over any set of plans is at most (1 + z)^(2n²). |
| Proof of Theorem 4, cut edges | `TopComb.Redistricting.cuts_injOn` | proved | A plan is determined by its set of cut edges. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Redistricting.exists_tendsto_zero_pow_isBigO_card_plans` | [Lean file](../../lib/TopComb/Redistricting/LowerBound.lean) | [Audit](../../lib/Audit/Redistricting.lean) |
| `TopComb.Redistricting.exists_tendsto_zero_pow_le_card_plans` | [Lean file](../../lib/TopComb/Redistricting/LowerBound.lean) | [Audit](../../lib/Audit/Redistricting.lean) |
| `TopComb.Redistricting.lowerBase_pow_le_card_plans` | [Lean file](../../lib/TopComb/Redistricting/LowerBound.lean) | [Audit](../../lib/Audit/Redistricting.lean) |
| `TopComb.Redistricting.tendsto_lowerBase` | [Lean file](../../lib/TopComb/Redistricting/LowerBound.lean) | [Audit](../../lib/Audit/Redistricting.lean) |
| `TopComb.Redistricting.centralBinom_pow_le_card_plans` | [Lean file](../../lib/TopComb/Redistricting/LowerBound.lean) | [Audit](../../lib/Audit/Redistricting.lean) |
| `TopComb.Redistricting.tendsto_card_compactPlans_div_card_plans` | [Lean file](../../lib/TopComb/Redistricting/Compactness.lean) | [Audit](../../lib/Audit/Redistricting.lean) |
| `TopComb.Redistricting.card_compactPlans_le` | [Lean file](../../lib/TopComb/Redistricting/Compactness.lean) | [Audit](../../lib/Audit/Redistricting.lean) |
| `TopComb.Redistricting.sum_pow_cutScore_le` | [Lean file](../../lib/TopComb/Redistricting/Compactness.lean) | [Audit](../../lib/Audit/Redistricting.lean) |
| `TopComb.Redistricting.cuts_injOn` | [Lean file](../../lib/TopComb/Redistricting/Plans.lean) | [Audit](../../lib/Audit/Redistricting.lean) |

## Differences from the paper

The proof of Theorem 2 uses two horizontal bands as in the paper, with another construction in each
band. In the paper, neighboring districts divide a set of n/2 free cells, and the plans with
disconnected districts are removed from the count. In the formal proof neighboring districts
exchange cells in a way that always gives connected districts.

The formal construction treats even and odd side lengths together. The paper describes the case that
4 divides n and shows figures for the other cases.

The proof of Theorem 4 bounds the number of sets of cut edges with a generating function. The paper
uses the largest binomial coefficient and Stirling's approximation. Both proofs use Theorem 2 and
the fact that the cut edges determine the plan.


## Not formalized

- Theorem 1: the number of plans is at most of the order (b + o(1))^(n²) with b = exp(4C/π) =
  3.2099…, where C is the constant of Catalan. This upper bound is announced in the abstract. The
  paper deduces it from the known asymptotics of the number of spanning trees of the grid.
- Lemma 3: the cut score of every plan lies between 2n^(3/2) − 2n and n(n − 1).
- The table of the numbers of plans for n ≤ 9, which the paper takes from the literature, and the
  open problems in the last section.

## Sources consulted

- arXiv:2311.13550v2 (full text)
