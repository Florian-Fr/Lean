# The chromatic number of Kneser hypergraphs

N. Alon, P. Frankl, L. Lovász, *The chromatic number of Kneser hypergraphs*, Transactions of the
American Mathematical Society 298(1), 359–370 (1986).

Source: doi:10.1090/S0002-9947-1986-0857448-8 — https://doi.org/10.1090/S0002-9947-1986-0857448-8

Formalized in this collection; the authors of the paper were not involved.

Determines the chromatic number of Kneser hypergraphs and treats asymptotic generalizations with a
relaxed pairwise intersection bound. Exact chromatic number theorem (Theorem 1.1), including
optimality.

Formalization: TopComb; AI coding agents under the direction of Florian Frick..

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.familyChromatic_kSets` | proved | For r≥2 multiplicity, k≥1 subset size, rk≤n, Lean gives χ=ceil((n−r(k−1))/(r−1)); hence any c-coloring with n≥rk+(c−1)(r−1) has a monochromatic tuple of r disjoint k-sets, matching printed theorem after exchanging its r,k variables. Equality includes sharpness. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.familyChromatic_kSets` | [Lean file](../../lib/TopComb/Kneser/AlmostBounds.lean) | [Audit](../../lib/Audit/Kneser.lean) |

## Differences from the paper

The paper's r is subset size and k is disjointness multiplicity; the Lean statement exchanges these
names and uses the exact chromatic-number formula with natural division.

The Kneser hypergraph is encoded by its colorings: TopComb.familyChromatic r F is the least number
of colors for the members of F such that no r pairwise disjoint members get the same color, and
kSets n k is the family of k-subsets of {0, …, n−1}. The equality contains the lower bound of the
paper and the coloring that shows equality.

The lower bound is derived from Kříž's colorability-defect bound
(TopComb.not_familyColorable_of_colorabilityDefect), proved for prime powers and extended to all r
by a product argument, as in arXiv:1710.09434, Theorems 2.2 and 4.1.


## Not formalized

- Corollary 1.2 for unequal desired multiplicities and Theorem 1.3 (small pairwise intersection)
  have not been located in Lean.

## Sources consulted

- https://web.math.princeton.edu/~nalon/PDFS/Publications/The%20chromatic%20number%20of%20Kneser%20hypergraphs.pdf
  (Theorems 1.1, 1.3, Corollary 1.2)
- https://cris.tau.ac.il/en/publications/the-chromatic-number-of-kneser-hypergraphs/
- https://arxiv.org/abs/math/0103146 (Ziegler, §2 and §4, restated theorem)
- https://arxiv.org/abs/0912.4748 (Meunier, §1, restated theorem)
