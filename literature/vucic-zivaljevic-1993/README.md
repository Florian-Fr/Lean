# Note on a conjecture of Sierksma

A. Vučić, R. T. Živaljević, *Note on a conjecture of Sierksma*, Discrete & Computational Geometry 9,
339–349 (1993).

Source: doi:10.1007/BF02189327 — https://doi.org/10.1007/BF02189327

Formalized in this collection; the authors of the paper were not involved.

A topological lower bound on the number of Tverberg partitions, and an analogous bound for generic
necklaces. Theorem 1 for every prime and every continuous map, and the bound for fair necklace
splittings.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.ManyTverberg.many_tverberg_partitions` | proved | Writing Λ=(p−1)(d+1), the theorem gives at least (p/2)^(Λ/2)/(p−1)! unordered collections of disjoint simplex faces with intersecting images. Lean proves exactly this bound, without assuming general position, also when p=2. |
| Theorem 1 (as Theorem 6.5.1 of Matoušek, Using the Borsuk–Ulam theorem) | `UsingBorsukUlam.theorem_6_5_1` | proved | The book package's statement of the same bound, (1/(p−1)!)·(p/2)^{N/2} with N = (d+1)(p−1), for every prime p and every map continuous on the simplex; proved by TopComb.ManyTverberg.many_tverberg_partitions. |
| Theorem 2, p. 348 | `TopComb.Necklace.many_necklace_splittings` | proved | For a prime p and n continuous measures on [0,1] with finitely many fair splittings, at least (1/(p−1)!)(p/2)^((p−1)n/2) fair splittings with (p−1)n cuts between p thieves, up to renaming the thieves. |
| Theorem 2, without a genericity assumption | `TopComb.Necklace.many_necklace_patterns` | proved | The same lower bound for the number of patterns of fair splittings, that is, of partitions of the set of (p−1)n + 1 pieces, for all continuous measures. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.ManyTverberg.many_tverberg_partitions` | [Lean file](../../lib/TopComb/Tverberg/ManyPartitions.lean) | [Audit](../../lib/Audit/PFoldIndex.lean) |
| `UsingBorsukUlam.theorem_6_5_1` | [Lean file](../../books/using-borsuk-ulam/UsingBorsukUlam/Chapter6.lean) | [Audit](../../books/using-borsuk-ulam/AuditChapter6.lean) |
| `TopComb.Necklace.many_necklace_splittings` | [Lean file](../../lib/TopComb/Necklace/ManySplittings.lean) | [Audit](../../lib/Audit/ManySplittings.lean) |
| `TopComb.Necklace.many_necklace_patterns` | [Lean file](../../lib/TopComb/Necklace/ManySplittings.lean) | [Audit](../../lib/Audit/ManySplittings.lean) |

## Differences from the paper

The printed theorem assumes an odd prime and general position of the continuous map; Lean covers all
primes and every continuous map on the simplex.

The simplex σ^N, N = (d+1)(p−1), is the standard simplex in ℝ^{N+1} and the map f is continuous on
it; d = 0 is allowed. Faces are nonempty vertex sets, the count is of sets {F₁, …, F_p} of pairwise
disjoint nonempty faces with f(F₁) ∩ ⋯ ∩ f(F_p) ≠ ∅, and the exponent N/2 is real. For p = 2 the
bound is 1, which is the topological Radon theorem.

The printed statement of Theorem 2 was not available for this comparison. The bound in Lean is the
one that the method of Theorem 1 gives for configurations with N = (p−1)n; the generic necklaces of
the paper are replaced by the hypothesis that the set of fair splittings is finite.


## Not formalized

- The remarks to Theorem 2 and the intermediate lemmas have not been compared.

## Sources consulted

- https://link.springer.com/content/pdf/10.1007/BF02189327.pdf (Theorem 1, pp. 340–341; Theorem 2,
  p. 348)
- J. Matoušek, Using the Borsuk–Ulam theorem, Theorem 6.5.1, p. 165 (restatement attributed to the
  paper)
