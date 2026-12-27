# Cutting a part from many measures

Pavle V. M. Blagojević, Nevena Palić, Pablo Soberón, Günter M. Ziegler, *Cutting a part from many
measures*, Forum Math. Sigma 7 (2019), e37.

Source: arXiv:1710.05118 — https://arxiv.org/abs/1710.05118

Formalized in this collection; the authors of the paper were not involved.

Space is divided into convex parts such that each part has a positive amount, or a prescribed
fraction, of many of the given measures. The number of measures that is needed is determined for
several forms of the problem. Theorems 1.3 to 1.10, with Corollary 1.7.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.3 | `TopComb.ManyMeasures.exists_isConvexFan_le_card_measure_pos` | proved | A convex fan each of whose parts has positive measure for at least c of the measures. |
| Theorem 1.4 | `TopComb.ManyMeasures.exists_isConvexPartition_card_pos_one` | proved | The same for a convex partition that divides one measure equally, for every number n of parts. |
| Theorem 1.5 | `TopComb.ManyMeasures.exists_isConvexPartition_card_pos_sum` | proved | The same for a convex partition that divides the sum of the measures equally, for every number n of parts. |
| Theorem 1.6 | `TopComb.ManyMeasures.exists_isConvexPartition_card_pos_first` | proved | The first d - 1 measures are divided equally, and every part has positive measure for at least c of the measures. |
| Corollary 1.7 | `TopComb.ManyMeasures.exists_isConvexPartition_card_pos_of_measure_univ_eq` | proved | If the other measures have equal total mass, their sum is divided equally as well. |
| Theorem 1.8 | `TopComb.ManyMeasures.exists_measures_forall_isConvexPartition_card_pos_le` | proved | The number of measures in Theorem 1.6 is best possible. |
| Theorem 1.9 | `TopComb.ManyMeasures.exists_isConvexPartition_card_fraction` | proved | Every part has at least an explicit fraction of c of the measures. |
| Theorem 1.10 | `TopComb.ManyMeasures.exists_isConvexPartition_card_prescribed_fraction` | proved | Every part has at least a prescribed fraction α < 1/n of c of the measures, for enough measures. |
| Theorem 1.10, second part | `TopComb.ManyMeasures.exists_isConvexPartition_card_prescribed_fraction_of_eq_intCast` | proved | One bound for the number of measures if (1 - α)/(1/n - α) is an integer. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.ManyMeasures.exists_isConvexFan_le_card_measure_pos` | [Lean file](../../lib/TopComb/ManyMeasures/FanTheorem.lean) | [Audit](../../lib/Audit/ManyMeasures.lean) |
| `TopComb.ManyMeasures.exists_isConvexPartition_card_pos_one` | [Lean file](../../lib/TopComb/ManyMeasures/PositiveParts.lean) | [Audit](../../lib/Audit/ManyMeasures.lean) |
| `TopComb.ManyMeasures.exists_isConvexPartition_card_pos_sum` | [Lean file](../../lib/TopComb/ManyMeasures/PositiveParts.lean) | [Audit](../../lib/Audit/ManyMeasures.lean) |
| `TopComb.ManyMeasures.exists_isConvexPartition_card_pos_first` | [Lean file](../../lib/TopComb/ManyMeasures/PositiveParts.lean) | [Audit](../../lib/Audit/ManyMeasures.lean) |
| `TopComb.ManyMeasures.exists_isConvexPartition_card_pos_of_measure_univ_eq` | [Lean file](../../lib/TopComb/ManyMeasures/PositiveParts.lean) | [Audit](../../lib/Audit/ManyMeasures.lean) |
| `TopComb.ManyMeasures.exists_measures_forall_isConvexPartition_card_pos_le` | [Lean file](../../lib/TopComb/ManyMeasures/Optimality.lean) | [Audit](../../lib/Audit/ManyMeasures.lean) |
| `TopComb.ManyMeasures.exists_isConvexPartition_card_fraction` | [Lean file](../../lib/TopComb/ManyMeasures/Fractions.lean) | [Audit](../../lib/Audit/ManyMeasures.lean) |
| `TopComb.ManyMeasures.exists_isConvexPartition_card_prescribed_fraction` | [Lean file](../../lib/TopComb/ManyMeasures/Fractions.lean) | [Audit](../../lib/Audit/ManyMeasures.lean) |
| `TopComb.ManyMeasures.exists_isConvexPartition_card_prescribed_fraction_of_eq_intCast` | [Lean file](../../lib/TopComb/ManyMeasures/Fractions.lean) | [Audit](../../lib/Audit/ManyMeasures.lean) |

## Differences from the paper

Theorems 1.4 and 1.5 are proved for every number of parts; the paper has prime powers.

Theorem 1.3 has another proof, with density points of measures.

A convex fan consists of the sectors between consecutive half-hyperplanes with a common boundary and
with angles at most π.

Theorems 1.6, 1.7, 1.9 and 1.10 include dimension one.


## Not formalized

- The theorems on equivariant maps of Sections 2 and 3, which the formal proofs do not use.

## Sources consulted

- arXiv:1710.05118v3 (full text)
