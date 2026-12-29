# Ham Sandwich with Mayo: A Stronger Conclusion to the Classical Ham Sandwich Theorem

John H. Elton, Theodore P. Hill, *Ham Sandwich with Mayo: A Stronger Conclusion to the Classical Ham
Sandwich Theorem*, arXiv (2009).

Source: arXiv:0901.2589 — https://arxiv.org/abs/0901.2589

Formalized in this collection; the authors of the paper were not involved.

For n finite Borel measures with compact support on ℝ^n there is a hyperplane that bisects all of
them and meets the support of each. In particular, n bounded sets have a common bisecting hyperplane
that touches the closure of each set, and n finite sets have one that contains a point of each.
Theorems 1 and 5, Lemma 2, Corollaries 3 and 7, and Examples 8, 9 and 10.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 5 | `TopComb.MassPartition.exists_hyperplane_bisects_inter_support` | proved | At most n nonzero finite Borel measures with compact support on a Euclidean space of dimension n ≥ 1 have a common bisecting hyperplane that meets the support of each. |
| Corollary 7 | `TopComb.MassPartition.exists_hyperplane_bisecting_bounded_sets` | proved | At most n nonempty bounded sets in a Euclidean space of dimension n ≥ 1 have a hyperplane that bisects each in Lebesgue measure and meets the closure of each. |
| Theorem 1 | `TopComb.MassPartition.exists_hyperplane_bisects_of_finite` | proved | At most n nonzero finite measures with finitely many atoms have a common bisecting hyperplane that has positive measure for each. |
| Corollary 3 | `TopComb.MassPartition.exists_hyperplane_bisecting_finsets` | proved | At most n nonempty finite sets have a common bisecting hyperplane that contains a point of each. |
| Lemma 2 | `TopComb.MassPartition.exists_hyperplane_bisects` | proved | At most n finite Borel measures have a common bisecting hyperplane. |
| Common form of Theorem 5 and Corollary 7 | `TopComb.MassPartition.exists_hyperplane_bisects_inter_nonempty` | proved | If finite measures are concentrated on nonempty compact sets, then some common bisecting hyperplane meets each of these sets. |
| Example 8 | `TopComb.MassPartition.bisecting_openDiscs_iff` | proved | For two pairs of open unit discs there is only one common bisecting line; it meets the closures of the two sets and does not meet the sets. |
| Example 9 | `TopComb.MassPartition.bisecting_closedDiscs` | proved | For two closed sets one common bisecting line misses one of the sets, and another one meets both. |
| Example 10 | `TopComb.MassPartition.rowAtoms_bisecting` | proved | For two atomic probability measures without compact support every common bisecting line is horizontal with height in [-1, 1] and does not meet the support of the second measure. |
| Examples, symmetric measures | `TopComb.MassPartition.bisects_iff_inner_eq_of_pointReflection` | proved | The bisecting hyperplanes of a finite measure that is symmetric about a point p of its support are the hyperplanes through p. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MassPartition.exists_hyperplane_bisects_inter_support` | [Lean file](../../lib/TopComb/MassPartition/HamSandwichSupport.lean) | [Audit](../../lib/Audit/HamSandwichSupport.lean) |
| `TopComb.MassPartition.exists_hyperplane_bisecting_bounded_sets` | [Lean file](../../lib/TopComb/MassPartition/HamSandwichSupport.lean) | [Audit](../../lib/Audit/HamSandwichSupport.lean) |
| `TopComb.MassPartition.exists_hyperplane_bisects_of_finite` | [Lean file](../../lib/TopComb/MassPartition/HamSandwichSupport.lean) | [Audit](../../lib/Audit/HamSandwichSupport.lean) |
| `TopComb.MassPartition.exists_hyperplane_bisecting_finsets` | [Lean file](../../lib/TopComb/MassPartition/HamSandwichSupport.lean) | [Audit](../../lib/Audit/HamSandwichSupport.lean) |
| `TopComb.MassPartition.exists_hyperplane_bisects` | [Lean file](../../lib/TopComb/MassPartition/HamSandwichSupport.lean) | [Audit](../../lib/Audit/HamSandwichSupport.lean) |
| `TopComb.MassPartition.exists_hyperplane_bisects_inter_nonempty` | [Lean file](../../lib/TopComb/MassPartition/HamSandwichSupport.lean) | [Audit](../../lib/Audit/HamSandwichSupport.lean) |
| `TopComb.MassPartition.bisecting_openDiscs_iff` | [Lean file](../../lib/TopComb/MassPartition/HamSandwichExamples.lean) | [Audit](../../lib/Audit/HamSandwichSupport.lean) |
| `TopComb.MassPartition.bisecting_closedDiscs` | [Lean file](../../lib/TopComb/MassPartition/HamSandwichExamples.lean) | [Audit](../../lib/Audit/HamSandwichSupport.lean) |
| `TopComb.MassPartition.rowAtoms_bisecting` | [Lean file](../../lib/TopComb/MassPartition/HamSandwichExamples.lean) | [Audit](../../lib/Audit/HamSandwichSupport.lean) |
| `TopComb.MassPartition.bisects_iff_inner_eq_of_pointReflection` | [Lean file](../../lib/TopComb/MassPartition/HamSandwichExamples.lean) | [Audit](../../lib/Audit/HamSandwichSupport.lean) |

## Differences from the paper

The measures in Theorem 5 are finite, as in the abstract of the paper, and not zero.

In Corollary 7 the sets are nonempty and bounded; they need not be Borel sets of positive measure.

Lemma 2 is proved for all finite Borel measures.

The proof treats all measures at once: a small point mass is added to each of them, and all but
countably many masses give a hyperplane that meets the supports. The paper proves the case of
finitely many atoms first and approximates.


## Not formalized

- Examples 4 and 6, which illustrate the theorems.
- The correction to a proof in an earlier paper of the second author.

## Sources consulted

- arXiv:0901.2589v3 (full text)
