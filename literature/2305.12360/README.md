# Extensions of the Colorful Helly Theorem for d-collapsible and d-Leray complexes

Minki Kim, Alan Lew, *Extensions of the Colorful Helly Theorem for d-collapsible and d-Leray
complexes*, preprint (2023).

Source: arXiv:2305.12360 — https://arxiv.org/abs/2305.12360

Formalized in this collection; the authors of the paper were not involved.

A theorem on matroids and d-collapsible or d-Leray complexes contains the matroidal colorful Helly
theorems of Kalai and Meshulam, the very colorful Helly theorem and the semi-intersecting colorful
Helly theorem. An application is an extension of Tverberg's theorem to larger sets of points.
Theorems 1.1, 1.2 and 1.4 to 1.10, Lemma 3.2, and Theorems 5.1, 6.1 and 6.2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 (Lovász) | `TopComb.Leray.exists_colorClass_nonempty_iInter` | proved | The colorful Helly theorem for convex sets with d + 1 colors. |
| Theorem 1.2 (Kalai, Meshulam) | `TopComb.Leray.IsCollapsible.exists_eRk_eq_and_eRk_compl_le` | proved | A d-collapsible complex that contains a matroid has a face of full rank whose complement has rank at most d. |
| Theorem 1.4 (Arocha, Bárány, Bracho, Fabila, Montejano) | `TopComb.Leray.exists_colorClasses_nonempty_iInter_of_card` | proved | The very colorful Helly theorem. |
| Theorem 1.5 (Montejano, Karasev) | `TopComb.Leray.exists_colorClass_nonempty_iInter_of_card_filter_le_one` | proved | The semi-intersecting colorful Helly theorem for d + 2 colors. |
| Theorem 1.6 | `TopComb.Leray.IsCollapsible.exists_mem_eRk_compl_le` | proved | The common generalization for a d-collapsible complex and a matroid on the same set: some face has rank at least r + 1 - m, and its complement has rank at most k - 1. |
| Theorem 1.7 | `TopComb.Leray.IsLeray.exists_eRk_compl_lt` | proved | The corresponding theorem for d-Leray complexes: some face has a complement of rank at most k - 1. |
| Theorem 1.8 | `TopComb.Leray.exists_colorClasses_nonempty_iInter` | proved | For convex sets with r colors the condition on the sets with at least k colors gives r - k + 1 color classes whose union is intersecting. |
| Theorem 1.9 | `TopComb.exists_partition_tverbergCenter` | proved | A set of more than n = (r - 1)(d + 1) points has a partition into r parts with a Tverberg center of size n. |
| Theorem 1.9, indexed points | `TopComb.exists_isTverbergCenter` | proved | The same for families of points, in which points may be repeated. |
| Theorem 1.9, the size of the center | `TopComb.exists_finset_forall_tverbergCenter` | proved | For every N there is a set of N points for which no partition into r parts has a Tverberg center with fewer than (r - 1)(d + 1) points. |
| Theorem 1.10 (Soberón, Strausz) | `TopComb.exists_partition_tolerant_tverberg` | proved | A set of at least (t + 1)(r - 1)(d + 1) + 1 points has a partition into r parts that is a Tverberg partition after the removal of any t points. |
| Theorem 1.10, indexed points | `TopComb.exists_tolerant_tverberg` | proved | The same for families of points. |
| Lemma 3.2 | `TopComb.Leray.toleranceMatroid_eRk` | proved | The rank function of the matroid of the sets that become independent after the removal of t elements. |
| Theorem 5.1 | `TopComb.Leray.IsLeray.exists_eRk_compl_lt_of_card_eq` | proved | The case m = 1 of Theorem 1.7 for sets of d + 1 elements. |
| Theorem 6.1 | `TopComb.Leray.exists_zero_mem_convexHull_insert` | proved | A very colorful Carathéodory theorem. |
| Theorem 6.2 | `TopComb.Leray.exists_zero_mem_convexHull_insert_of_forall_color` | proved | For d + m colors a colorful set A ∪ B with \|A\| = d and \|B\| = m such that 0 lies in the convex hull of A together with any point of B. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Leray.exists_colorClass_nonempty_iInter` | [Lean file](../../lib/TopComb/Leray/VeryColorfulHelly.lean) | [Audit](../../lib/Audit/VeryColorfulHelly.lean) |
| `TopComb.Leray.IsCollapsible.exists_eRk_eq_and_eRk_compl_le` | [Lean file](../../lib/TopComb/Leray/MatroidCollapsible.lean) | [Audit](../../lib/Audit/VeryColorfulHelly.lean) |
| `TopComb.Leray.exists_colorClasses_nonempty_iInter_of_card` | [Lean file](../../lib/TopComb/Leray/VeryColorfulHelly.lean) | [Audit](../../lib/Audit/VeryColorfulHelly.lean) |
| `TopComb.Leray.exists_colorClass_nonempty_iInter_of_card_filter_le_one` | [Lean file](../../lib/TopComb/Leray/VeryColorfulHelly.lean) | [Audit](../../lib/Audit/VeryColorfulHelly.lean) |
| `TopComb.Leray.IsCollapsible.exists_mem_eRk_compl_le` | [Lean file](../../lib/TopComb/Leray/MatroidCollapsible.lean) | [Audit](../../lib/Audit/VeryColorfulHelly.lean) |
| `TopComb.Leray.IsLeray.exists_eRk_compl_lt` | [Lean file](../../lib/TopComb/Leray/ToleranceLeray.lean) | [Audit](../../lib/Audit/VeryColorfulHelly.lean) |
| `TopComb.Leray.exists_colorClasses_nonempty_iInter` | [Lean file](../../lib/TopComb/Leray/VeryColorfulHelly.lean) | [Audit](../../lib/Audit/VeryColorfulHelly.lean) |
| `TopComb.exists_partition_tverbergCenter` | [Lean file](../../lib/TopComb/Convex/TverbergCenter.lean) | [Audit](../../lib/Audit/VeryColorfulHelly.lean) |
| `TopComb.exists_isTverbergCenter` | [Lean file](../../lib/TopComb/Convex/TverbergCenter.lean) | [Audit](../../lib/Audit/VeryColorfulHelly.lean) |
| `TopComb.exists_finset_forall_tverbergCenter` | [Lean file](../../lib/TopComb/Convex/TverbergCenterSharp.lean) | [Audit](../../lib/Audit/VeryColorfulHelly.lean) |
| `TopComb.exists_partition_tolerant_tverberg` | [Lean file](../../lib/TopComb/Convex/TverbergCenter.lean) | [Audit](../../lib/Audit/VeryColorfulHelly.lean) |
| `TopComb.exists_tolerant_tverberg` | [Lean file](../../lib/TopComb/Convex/TverbergCenter.lean) | [Audit](../../lib/Audit/VeryColorfulHelly.lean) |
| `TopComb.Leray.toleranceMatroid_eRk` | [Lean file](../../lib/TopComb/Leray/ToleranceMatroid.lean) | [Audit](../../lib/Audit/VeryColorfulHelly.lean) |
| `TopComb.Leray.IsLeray.exists_eRk_compl_lt_of_card_eq` | [Lean file](../../lib/TopComb/Leray/ToleranceLeray.lean) | [Audit](../../lib/Audit/VeryColorfulHelly.lean) |
| `TopComb.Leray.exists_zero_mem_convexHull_insert` | [Lean file](../../lib/TopComb/Leray/VeryColorfulHelly.lean) | [Audit](../../lib/Audit/VeryColorfulHelly.lean) |
| `TopComb.Leray.exists_zero_mem_convexHull_insert_of_forall_color` | [Lean file](../../lib/TopComb/Leray/VeryColorfulHelly.lean) | [Audit](../../lib/Audit/VeryColorfulHelly.lean) |

## Differences from the paper

The conditions d ≥ 1 and r ≥ d + 1 are not needed. Color classes may be empty, and the sets and
points form indexed families.

Theorem 1.4 has the hypothesis that there are at least d + 1 sets, which holds if every color
occurs.

The Leray property is stated for homology with coefficients in a field.

The proof of Theorem 1.10 uses a theorem of Soberón on cyclic shifts of the colors.


## Not formalized

- Conjectures 7.1 and 7.2.

## Sources consulted

- arXiv:2305.12360v1 (full text)
