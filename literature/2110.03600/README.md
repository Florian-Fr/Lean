# Fair distributions for more participants than allocations

Pablo Soberón, *Fair distributions for more participants than allocations*, Proceedings of the
American Mathematical Society, Series B 9, no. 38, 404–414 (2022).

Source: arXiv:2110.03600 — https://arxiv.org/abs/2110.03600

Formalized in this collection; the authors of the paper were not involved.

Weakly KKM covers by more participants than pieces; cake divisions that remain envy-free after some
participants leave. Theorem 4.1 and Theorem 1.3.

Formalization: TopComb library (lib/TopComb/FairDivision/WeakKKM.lean).

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 4.1 | `TopComb.FairDivision.weak_kkm` | proved | For k ≤ n and a k-weakly KKM family of n covers of the simplex there is an injection π : [k] → [n] with ⋂_j A^{π(j)}_j ≠ ∅. |
| Theorem 1.3 | `TopComb.FairDivision.fair_partition_after_deletions` | proved | For k ≤ r ≤ n and r-hungry participants with closed preferences there is a division into k intervals such that, after any set of at most ⌈(r−k)/k⌉ participants leaves, the pieces can be distributed among k different remaining participants, each receiving a preferred piece. |
| Theorem 1.3 (simplex form) | `TopComb.FairDivision.weak_kkm_after_deletions` | proved | The covering form of Theorem 1.3 on the simplex. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.FairDivision.weak_kkm` | [Lean file](../../lib/TopComb/FairDivision/WeakKKM.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.FairDivision.fair_partition_after_deletions` | [Lean file](../../lib/TopComb/FairDivision/WeakKKM.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.FairDivision.weak_kkm_after_deletions` | [Lean file](../../lib/TopComb/FairDivision/WeakKKM.lean) | [Audit](../../lib/Audit/Literature.lean) |

## Differences from the paper

“Which ⌈(r−k)/k⌉ guests do not show up” is read as any set of at most ⌈(r−k)/k⌉ absentees; the
quantifier order (division, then absentees, then the assignment) is the paper's.

Closed preferences are closed sets in the ambient ℝ^k; intersecting with the simplex makes this
equivalent. With r = k and no absentees, Theorem 1.3 gives Theorem 1.1.


## Not formalized

- Corollary 1.4, Theorem 1.5 and the other applications are not formalized.

## Sources consulted

- https://arxiv.org/abs/2110.03600 (TeX e-print: Theorems 1.1 and 1.3, Definition 2.3, Lemma 3.2 and
  Theorem 4.1; read on 2026-12-21)
- Bibliography of arXiv:2509.07247 (journal reference)
