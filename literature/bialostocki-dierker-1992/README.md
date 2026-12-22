# On the Erdős–Ginzburg–Ziv theorem and the Ramsey numbers for stars and matchings

A. Bialostocki, P. Dierker, *On the Erdős–Ginzburg–Ziv theorem and the Ramsey numbers for stars and
matchings*, Discrete Mathematics 110(1–3), 1–8 (1992).

Source: doi:10.1016/0012-365X(92)90695-C — https://www.sciencedirect.com/science/article/pii/0012365X9290695C

Formalized in this collection; the authors of the paper were not involved.

Coloring edges by residues forces zero-sum stars and matchings. The two main results identified in
the abstract and introduction.

Formalization: ZeroSumRamsey, paper package 2310.17065.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 5, pp. 1–2 | `ZeroSumRamsey.even_star_zero` | proved | For positive even m, an edge labeling of K_{2m−1} by ℤ/m contains a star of m edges with sum zero. |
| Theorem 8, pp. 1–2 | `ZeroSumRamsey.disjoint_matching_zero` | proved | For m,r > 0, any labeling of the r-subsets of (r + 1)m − 1 vertices by ℤ/m admits m disjoint r-subsets with sum zero. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `ZeroSumRamsey.even_star_zero` | [Lean file](../../papers/2310.17065/ZeroSumRamsey/StarsAndMatchings.lean) | [Audit](../../papers/2310.17065/Audit.lean) |
| `ZeroSumRamsey.disjoint_matching_zero` | [Lean file](../../papers/2310.17065/ZeroSumRamsey/StarsAndMatchings.lean) | [Audit](../../papers/2310.17065/Audit.lean) |

## Differences from the paper

Theorem 8 already allows arbitrary uniformity r. The introduction explicitly takes r = 1 to recover
Erdős–Ginzburg–Ziv. Caro (1991) allows a modulus dividing the matching size. Lean makes positivity
explicit and represents the star by a center and an injective list of leaves.


## Not formalized

- The intermediate lemmas of the original proof are outside this mapping.

## Sources consulted

- https://www.sciencedirect.com/science/article/pii/0012365X9290695C (publisher text, p. 1 and
  introduction p. 2, Theorems 5 and 8)
