# Optimal bounds for the colored Tverberg problem

P. V. M. Blagojević, B. Matschke, G. M. Ziegler, *Optimal bounds for the colored Tverberg problem*,
Journal of the European Mathematical Society 17(4), 739–754 (2015).

Source: arXiv:0910.4987 — https://arxiv.org/abs/0910.4987

Formalized in this collection; the authors of the paper were not involved.

A strengthening of prime-multiplicity topological Tverberg with color constraints. Theorem 2.1,
special case Theorem 2.2, and the partition-existence upper bounds of Corollaries 2.3 and 2.4(i).

Formalization: TopComb; AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.1 | `TopComb.optimal_colored_tverberg` | proved | For prime r, dim N ≥ (r−1)(d+1), arbitrary coloring with classes of size at most r−1 and continuity only on the rainbow subcomplex; produces r pairwise disjoint rainbow faces whose images meet. |
| Theorem 2.1 (whole-simplex form) | `TopComb.optimal_colored_tverberg_simplex` | proved | The whole-simplex hypothesis and conclusion are explicit; dimension bound ≥ instead of = and d may be zero. |
| Theorem 2.2 | `TopComb.bmz_core` | proved | The fixed BMZ complex comprises d+1 classes of size r−1 and one singleton; prime r and d≥1. Map only needs continuity on this complex. |
| Corollary 2.3 (existence bound) | `TopComb.colored_tverberg_of_succ_prime` | proved | With prime r in Lean, r−1 parts and (r−1)(d+1) vertices, class sizes ≤r−1. This is the existence part for r−1 in the printed assertion. |
| Corollary 2.4(i) (upper bound) | `TopComb.colored_tverberg_two_mul` | proved | For all r≥2, d+1 classes each ≥2r−2, finds r pairwise disjoint rainbow faces with meeting images. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.optimal_colored_tverberg` | [Lean file](../../lib/TopComb/ColoredTverberg/Main.lean) | [Audit](../../lib/Audit/ColoredTverberg.lean) |
| `TopComb.optimal_colored_tverberg_simplex` | [Lean file](../../lib/TopComb/ColoredTverberg/Main.lean) | [Audit](../../lib/Audit/ColoredTverberg.lean) |
| `TopComb.bmz_core` | [Lean file](../../lib/TopComb/ColoredTverberg/Core.lean) | [Audit](../../lib/Audit/ColoredTverberg.lean) |
| `TopComb.colored_tverberg_of_succ_prime` | [Lean file](../../lib/TopComb/ColoredTverberg/Corollaries.lean) | [Audit](../../lib/Audit/ColoredTverberg.lean) |
| `TopComb.colored_tverberg_two_mul` | [Lean file](../../lib/TopComb/ColoredTverberg/Bertrand.lean) | [Audit](../../lib/Audit/ColoredTverberg.lean) |

## Differences from the paper

Theorem 2.1 has a larger simplex range, d=0 allowed, and the main declaration asks for continuity
only on the rainbow complex.

Corollaries 2.3 and 2.4(i) are existence statements, not explicit equalities/inequalities about
defined minimum functions t(d,r), tt(d,r); the lower bounds have not been identified as named
declarations.

Theorem 2.1: the colors form an arbitrary type; the conclusion gives r nonempty, pairwise disjoint
rainbow faces (condition (A)) whose images have a common point.

Theorem 2.2 uses the standard coloring bmzCol r d (d+1 consecutive blocks of r−1 vertices and a
final singleton class); every coloring as in the paper is of this form after renumbering the
vertices.

Corollary 2.3 is stated in partition form, tt(d, r−1) ≤ r−1 for prime r; the printed form with
classes of size at least r−1 follows by selecting r−1 vertices of each class.


## Not formalized

- Corollary 2.4(ii) (the asymptotic bound through the Lou–Yao estimate for primes in short
  intervals) and the applications in Corollaries 2.6–2.8 (halving hyperplanes, the second selection
  lemma, halving facets); 2.5 is a remark, not a corollary. Subsequent obstruction computations are
  not mapped here.
- The lower bounds r ≤ t(d, r) in Corollaries 2.3 and 2.4.
- Proposition 4.1 (the direct approach through square chessboard complexes does not apply to the
  colored problem).

## Sources consulted

- https://ems.press/journals/jems/articles/12410 (DOI 10.4171/JEMS/516)
- https://arxiv.org/pdf/0910.4987 (v3, §2, pp. 3–5)
- https://arxiv.org/pdf/0910.4987v3 (Remark 2.5 and Corollaries 2.6–2.8, pp. 4–5; Proposition 4.1)
