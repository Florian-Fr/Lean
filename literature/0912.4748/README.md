# The chromatic number of almost stable Kneser hypergraphs

Frédéric Meunier, *The chromatic number of almost stable Kneser hypergraphs*, Journal of
Combinatorial Theory, Series A 118(6), 1820–1828 (2011).

Source: arXiv:0912.4748 — https://arxiv.org/abs/0912.4748

Formalized in this collection; the authors of the paper were not involved.

The Kneser chromatic number is preserved by restricting to sparse subsets; the paper proves the
prime-uniformity case for almost 2-stable sets and a composite reduction. Theorem 1 in a stronger
all-r form, and Theorem 2 (Schrijver).

Formalization: IntersectionPatterns (papers/1607.01003) and TopComb..

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `IntersectionPatterns.meunier_almostStable` | proved | For every r≥2, k≥1 and n≥rk, χ of almost-stable k-sets equals χ of all k-sets. Printed theorem restricts to prime p; IsAlmostStable means no consecutive indices, not necessarily excluding the endpoints pair. |
| Theorem 2 | `TopComb.familyChromatic_two_stable_kSets` | proved | Specialize r=2: chromatic number of cyclically 2-stable k-sets equals n−2k+2, matching Schrijver's theorem. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `IntersectionPatterns.meunier_almostStable` | [Lean file](../../papers/1607.01003/IntersectionPatterns/StableKneser.lean) | [Audit](../../papers/1607.01003/AuditPart2.lean) |
| `TopComb.familyChromatic_two_stable_kSets` | [Lean file](../../lib/TopComb/Kneser/StableBounds.lean) | [Audit](../../lib/Audit/Kneser.lean) |

## Differences from the paper

Theorem 1 is stronger in uniformity: all r≥2 rather than prime p; k≥1 excludes degenerate zero-sized
sets.

The chromatic number is that of the coloring problem TopComb.familyChromatic r (no r pairwise
disjoint members of one color). The equality is with the value ⌈(n−(k−1)r)/(r−1)⌉ for all k-subsets
(TopComb.familyChromatic_kSets), so it contains both the lower bound of Theorem 1 and the equality
the paper derives from it with Erdős's coloring.

The proof goes through the cyclically 2-stable k-subsets, as in arXiv:1710.09434, Theorem 3.6.


## Not formalized

- Corollary 1 concerns almost 2^{μ(r)}-stable sets; for r prime it is the case r = p of Theorem 1
  above, but for r with at least two prime factors (counted with multiplicity) it is not a
  consequence of the all-r almost 2-stable equality alone, and no declaration was located.

## Sources consulted

- https://arxiv.org/pdf/0912.4748 (Theorems 1–2, Corollary 1, Lemmas 1–2)
- https://doi.org/10.1016/j.jcta.2011.02.010
