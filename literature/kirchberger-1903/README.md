# Über Tchebychefsche Annäherungsmethoden

P. Kirchberger, *Über Tchebychefsche Annäherungsmethoden*, Mathematische Annalen 57, 509–540 (1903).

Source: https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0057/LOG_0051.pdf — https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0057/LOG_0051.pdf

Formalized in this collection; the authors of the paper were not involved.

Strict separation of two finite point sets in dimension d can be tested on subfamilies of size at
most d + 2. The affine specialization of the sign criterion on pp. 520–521, as stated by Rademacher
and Schoenberg on p. 246.

Formalization: TopComb, convexity library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Satz IV, pp. 520–521, affine specialization | `TopComb.strict_kirchberger` | proved | For two finite nonempty labeled families, strict affine separation is equivalent to feasibility on all subfamilies of size at most d + 2. |
| Exact-size formulation, Rademacher–Schoenberg p. 246 | `TopComb.strict_kirchberger_exact` | proved | If there are at least d + 2 labels in total, testing exactly d + 2 suffices. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.strict_kirchberger` | [Lean file](../../lib/TopComb/Convex/StrictKirchberger.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.strict_kirchberger_exact` | [Lean file](../../lib/TopComb/Convex/StrictKirchberger.lean) | [Audit](../../lib/Audit/Literature.lean) |

## Differences from the paper

Satz IV concerns signs of a linear combination of p functions at finitely many points. Take the d
coordinate functions and the constant 1, so p = d + 1 and the local test has size p + 1 = d + 2.
Assign opposite signs to the two sets. The affine criterion is stated explicitly under Kirchberger’s
name in the 1950 article.

Lean uses disjoint labels even at coinciding positions. On a one-color subfamily a constant strict
inequality suffices. On the full family both signs occur, forcing a nonzero normal. The exact-size
statement includes the needed lower bound on the number of labels.


## Not formalized

- The broader approximation problem, general function systems and infinite point sets.

## Sources consulted

- https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0057/LOG_0051.pdf (Göttingen scan, pp.
  509, 520–521, Satz IV and its interpretation, and p. 523, §3)
- https://www.cambridge.org/core/services/aop-cambridge-core/content/view/316606B92BF54884E585274C26BBCD14/S0008414X00025803a.pdf/div-class-title-helly-s-theorems-on-convex-domains-and-tchebycheff-s-approximation-problem-div.pdf
  (Rademacher and Schoenberg, p. 246, Theorem of Paul Kirchberger, and reference [5])
