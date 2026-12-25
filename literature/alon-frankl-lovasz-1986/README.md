# The chromatic number of Kneser hypergraphs

N. Alon, P. Frankl, L. Lovász, *The chromatic number of Kneser hypergraphs*, Transactions of the
American Mathematical Society 298(1), 359–370 (1986).

Source: doi:10.1090/S0002-9947-1986-0857448-8 — https://doi.org/10.1090/S0002-9947-1986-0857448-8

Formalized in this collection; the authors of the paper were not involved.

Determines the chromatic number of Kneser hypergraphs and treats asymptotic generalizations with a
relaxed pairwise intersection bound. Theorem 1.1 with optimality, Corollary 1.2 and both parts of
Theorem 1.3.

Formalization: TopComb; AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.familyChromatic_kSets` | proved | For r≥2 multiplicity, k≥1 subset size, rk≤n, Lean gives χ=ceil((n−r(k−1))/(r−1)); hence any c-coloring with n≥rk+(c−1)(r−1) has a monochromatic tuple of r disjoint k-sets, matching printed theorem after exchanging its r,k variables. Equality includes sharpness. |
| Theorem 1.1, form with prescribed multiplicities | `TopComb.exists_monochromatic_disjoint` | proved | A coloring of the r-subsets of an n-set with c colors, n ≥ kr + (c−1)(k−1), has k pairwise disjoint sets of one color. |
| Corollary 1.2 | `TopComb.exists_disjoint_of_color` | proved | For numbers k_i with largest value k_{i₀} and n ≥ r·k_{i₀} + Σ_{i≠i₀}(k_i−1), every coloring of the r-subsets has k_i pairwise disjoint sets of color i for some i. |
| Theorem 1.3 (1) | `TopComb.exists_monochromatic_card_inter_lt` | proved | For ε > 0, k ≥ 2 and s < r there is n₀ such that for n ≥ n₀ and t(k−1) ≤ (1−ε)T(n,r,s) every coloring of the r-subsets of an n-set with t colors has k sets of one color whose pairwise intersections have fewer than s elements. T(n,r,s) is the least number of s-subsets that meet every r-subset in a member. |
| Theorem 1.3 (2) | `TopComb.exists_monochromatic_card_inter_lt_two` | proved | For s = 2 and r ≥ 3 the bound with T(n,r,2)/(k−1) colors is exact for large n: t(k−1) < T(n,r,2) colors force the k sets. |
| Theorem 1.3, optimality | `TopComb.exists_coloring_card_inter_two_iff` | proved | For large n a coloring with t colors without k such sets exists if and only if T(n,r,2) ≤ t(k−1). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.familyChromatic_kSets` | [Lean file](../../lib/TopComb/Kneser/AlmostBounds.lean) | [Audit](../../lib/Audit/Kneser.lean) |
| `TopComb.exists_monochromatic_disjoint` | [Lean file](../../lib/TopComb/Kneser/UnequalMultiplicities.lean) | [Audit](../../lib/Audit/KneserIntersections.lean) |
| `TopComb.exists_disjoint_of_color` | [Lean file](../../lib/TopComb/Kneser/UnequalMultiplicities.lean) | [Audit](../../lib/Audit/KneserIntersections.lean) |
| `TopComb.exists_monochromatic_card_inter_lt` | [Lean file](../../lib/TopComb/Kneser/SmallIntersections.lean) | [Audit](../../lib/Audit/KneserIntersections.lean) |
| `TopComb.exists_monochromatic_card_inter_lt_two` | [Lean file](../../lib/TopComb/Kneser/SmallIntersections.lean) | [Audit](../../lib/Audit/KneserIntersections.lean) |
| `TopComb.exists_coloring_card_inter_two_iff` | [Lean file](../../lib/TopComb/Kneser/SmallIntersections.lean) | [Audit](../../lib/Audit/KneserIntersections.lean) |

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

In the files for Corollary 1.2 and Theorem 1.3 the letters are those of the paper: r is the size of
the sets and k the number of sets. The proof of Theorem 1.3 uses sets contained in many members
where the paper uses delta-systems, and a supersaturation bound for cliques that is linear in the
deficit in place of the theorem of Bollobás.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- https://web.math.princeton.edu/~nalon/PDFS/Publications/The%20chromatic%20number%20of%20Kneser%20hypergraphs.pdf
  (Theorems 1.1, 1.3, Corollary 1.2)
- https://cris.tau.ac.il/en/publications/the-chromatic-number-of-kneser-hypergraphs/
- https://arxiv.org/abs/math/0103146 (Ziegler, §2 and §4, restated theorem)
- https://arxiv.org/abs/0912.4748 (Meunier, §1, restated theorem)
