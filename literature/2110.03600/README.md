# Fair distributions for more participants than allocations

Pablo Soberón, *Fair distributions for more participants than allocations*, Proceedings of the
American Mathematical Society, Series B 9, no. 38, 404–414 (2022).

Source: arXiv:2110.03600 — https://arxiv.org/abs/2110.03600

Formalized in this collection; the authors of the paper were not involved.

Weakly KKM covers by more participants than pieces; cake divisions that remain envy-free after some
participants leave. Theorems 1.1–1.3, 1.5 and 4.1, Corollary 1.4 and Lemma 3.2.

Formalization: TopComb library (lib/TopComb/FairDivision/WeakKKM.lean and SecretiveGuest.lean).

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 4.1 | `TopComb.FairDivision.weak_kkm` | proved | For k ≤ n and a k-weakly KKM family of n covers of the simplex there is an injection π : [k] → [n] with ⋂_j A^{π(j)}_j ≠ ∅. |
| Theorem 1.3 | `TopComb.FairDivision.fair_partition_after_deletions` | proved | For k ≤ r ≤ n and r-hungry participants with closed preferences there is a division into k intervals such that, after any set of at most ⌈(r−k)/k⌉ participants leaves, the pieces can be distributed among k different remaining participants, each receiving a preferred piece. |
| Theorem 1.3 (simplex form) | `TopComb.FairDivision.weak_kkm_after_deletions` | proved | The covering form of Theorem 1.3 on the simplex. |
| Theorem 1.2 | `TopComb.FairDivision.fair_partition_secretive` | proved | d + 1 pieces, N ≥ d guests besides Alice, closed preferences, and any N − d + 1 guests include one who prefers a piece of positive length: some division works for every choice of Alice. |
| Theorem 1.2 (simplex form) | `TopComb.FairDivision.weak_kkm_secretive` | proved | The covering form on the simplex. |
| Theorem 1.5 | `TopComb.FairDivision.rent_division` | proved | d + 1 rooms and n ≥ d + 1 potential tenants: there are prices and an assignment of all rooms to different tenants who accept them. |
| Rental form of Theorem 1.3 | `TopComb.FairDivision.rent_division_after_deletions` | proved | Prices that work after any at most ⌈(r − k)/k⌉ tenants are absent, k = d + 1. |
| Rental form of Theorem 1.2 | `TopComb.FairDivision.rent_division_secretive` | proved | Prices that work for every room of a secretive tenant. |
| Lemma 3.2 (use in the proof) | `TopComb.FairDivision.matching_after_deletions` | proved | The matching that survives the removal of at most ⌈(r − k)/k⌉ rows. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.FairDivision.weak_kkm` | [Lean file](../../lib/TopComb/FairDivision/WeakKKM.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.FairDivision.fair_partition_after_deletions` | [Lean file](../../lib/TopComb/FairDivision/WeakKKM.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.FairDivision.weak_kkm_after_deletions` | [Lean file](../../lib/TopComb/FairDivision/WeakKKM.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.FairDivision.fair_partition_secretive` | [Lean file](../../lib/TopComb/FairDivision/SecretiveGuest.lean) | [Audit](../../lib/Audit/SecretiveGuest.lean) |
| `TopComb.FairDivision.weak_kkm_secretive` | [Lean file](../../lib/TopComb/FairDivision/SecretiveGuest.lean) | [Audit](../../lib/Audit/SecretiveGuest.lean) |
| `TopComb.FairDivision.rent_division` | [Lean file](../../lib/TopComb/FairDivision/SecretiveGuest.lean) | [Audit](../../lib/Audit/SecretiveGuest.lean) |
| `TopComb.FairDivision.rent_division_after_deletions` | [Lean file](../../lib/TopComb/FairDivision/SecretiveGuest.lean) | [Audit](../../lib/Audit/SecretiveGuest.lean) |
| `TopComb.FairDivision.rent_division_secretive` | [Lean file](../../lib/TopComb/FairDivision/SecretiveGuest.lean) | [Audit](../../lib/Audit/SecretiveGuest.lean) |
| `TopComb.FairDivision.matching_after_deletions` | [Lean file](../../lib/TopComb/FairDivision/WeakKKM.lean) | [Audit](../../lib/Audit/Literature.lean) |

## Differences from the paper

“Which ⌈(r−k)/k⌉ guests do not show up” is read as any set of at most ⌈(r−k)/k⌉ absentees; the
quantifier order (division, then absentees, then the assignment) is the paper's.

Closed preferences are closed sets in the ambient ℝ^k; intersecting with the simplex makes this
equivalent. With r = k and no absentees, Theorem 1.3 gives Theorem 1.1.

Corollary 1.4 is Theorem 1.3 with r = k + 1, where one participant may be absent.


## Not formalized

- Lemma 3.1 has no separate statement.

## Sources consulted

- https://arxiv.org/abs/2110.03600 (TeX e-print, complete)
- Bibliography of arXiv:2509.07247 (journal reference)
