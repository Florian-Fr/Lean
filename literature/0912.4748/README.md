# The chromatic number of almost stable Kneser hypergraphs

Frédéric Meunier, *The chromatic number of almost stable Kneser hypergraphs*, Journal of
Combinatorial Theory, Series A 118(6), 1820–1828 (2011).

Source: arXiv:0912.4748 — https://arxiv.org/abs/0912.4748

Formalized in this collection; the authors of the paper were not involved.

The Kneser chromatic number is preserved by restricting to sparse subsets; the paper proves the
prime-uniformity case for almost 2-stable sets and a composite reduction. Theorems 1 and 2, Lemma 2
and Corollary 1.

Formalization: IntersectionPatterns (papers/1607.01003) and TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `IntersectionPatterns.meunier_almostStable` | proved | For every r≥2, k≥1 and n≥rk, χ of almost-stable k-sets equals χ of all k-sets. Printed theorem restricts to prime p; IsAlmostStable means no consecutive indices, not necessarily excluding the endpoints pair. |
| Theorem 2 | `TopComb.familyChromatic_two_stable_kSets` | proved | Specialize r=2: chromatic number of cyclically 2-stable k-sets equals n−2k+2, matching Schrijver's theorem. |
| Theorem 1 | `TopComb.familyChromatic_isSeparated_two` | proved | For every r ≥ 2, k ≥ 1 and n ≥ rk, the almost 2-stable k-subsets of {0, …, n−1} have r-uniform Kneser chromatic number ⌈(n−r(k−1))/(r−1)⌉. The printed theorem is the case of a prime r. |
| Lemma 2 | `TopComb.familyChromatic_isSeparated_mul` | proved | If the chromatic number of the almost s₁-stable sets for uniformity r₁ and of the almost s₂-stable sets for r₂ has the conjectured value for all parameters, so has that of the almost s₁s₂-stable sets for uniformity r₁r₂. |
| Corollary 1 | `TopComb.familyChromatic_isSeparated_two_pow_cardFactors` | proved | For r ≥ 2 with μ(r) prime factors counted with multiplicity, k ≥ 1 and n ≥ rk, the almost 2^{μ(r)}-stable k-subsets have r-uniform Kneser chromatic number ⌈(n−r(k−1))/(r−1)⌉, as printed. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `IntersectionPatterns.meunier_almostStable` | [Lean file](../../papers/1607.01003/IntersectionPatterns/StableKneser.lean) | [Audit](../../papers/1607.01003/AuditPart2.lean) |
| `TopComb.familyChromatic_two_stable_kSets` | [Lean file](../../lib/TopComb/Kneser/StableBounds.lean) | [Audit](../../lib/Audit/Kneser.lean) |
| `TopComb.familyChromatic_isSeparated_two` | [Lean file](../../lib/TopComb/Kneser/SeparatedSets.lean) | [Audit](../../lib/Audit/SeparatedKneser.lean) |
| `TopComb.familyChromatic_isSeparated_mul` | [Lean file](../../lib/TopComb/Kneser/SeparatedSets.lean) | [Audit](../../lib/Audit/SeparatedKneser.lean) |
| `TopComb.familyChromatic_isSeparated_two_pow_cardFactors` | [Lean file](../../lib/TopComb/Kneser/SeparatedSets.lean) | [Audit](../../lib/Audit/SeparatedKneser.lean) |

## Differences from the paper

Theorem 1 is stronger in uniformity: all r≥2 rather than prime p; k≥1 excludes degenerate zero-sized
sets.

The chromatic number is that of the coloring problem TopComb.familyChromatic r (no r pairwise
disjoint members of one color). The equality is with the value ⌈(n−(k−1)r)/(r−1)⌉ for all k-subsets
(TopComb.familyChromatic_kSets), so it contains both the lower bound of Theorem 1 and the equality
the paper derives from it with Erdős's coloring.

The proof goes through the cyclically 2-stable k-subsets, as in arXiv:1710.09434, Theorem 3.6.

IsSeparated s: any two different elements differ by at least s, without a condition across the ends;
this is “almost s-stable” in the paper.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- https://arxiv.org/pdf/0912.4748 (Theorems 1–2, Corollary 1, Lemmas 1–2)
- https://doi.org/10.1016/j.jcta.2011.02.010
