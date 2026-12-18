# The colored Tverberg's problem and complexes of injective functions

R. T. Živaljević, S. T. Vrećica, *The colored Tverberg's problem and complexes of injective
functions*, Journal of Combinatorial Theory, Series A 61(2), 309–318 (1992).

Source: doi:10.1016/0097-3165(92)90028-S — https://doi.org/10.1016/0097-3165(92)90028-S

Formalized in this collection; the authors of the paper were not involved.

Upper bounds on the number of points per color sufficient for a colored Tverberg partition. The
original affine bounds (Theorem 1 and Proposition 2) follow from the stronger 2r−2 partition
theorem. Theorem 3 and Proposition 1 are covered by a stronger general chessboard connectivity
bound.

Formalization: TopComb; AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 and Proposition 2 | `TopComb.colored_tverberg_affine` | proved | For r≥2, d+1 pairwise disjoint sets of cardinality ≥2r−2, produces r disjoint subsets each meeting each color in exactly one point with intersecting convex hulls. This strengthens both original affine bounds 2r−1 for prime r and 4r−1 in general. |
| Topological strengthening of Theorem 1 / Proposition 2 (later BMZ Cor. 2.4(i)) | `TopComb.colored_tverberg_two_mul` | proved | The topological result on rainbow faces only requires continuity on the rainbow complex; class sizes ≥2r−2. |
| Topological colored Tverberg theorem (Matoušek, Theorem 6.8.2, attributed to this paper) | `UsingBorsukUlam.theorem_6_8_2` | proved | For p prime, d ≥ 1 and d+1 color classes of exactly 2p−1 vertices, every map continuous on the rainbow complex has p pairwise disjoint rainbow faces whose images meet; derived from TopComb.colored_tverberg_two_mul. |
| Theorem 3 and Proposition 1 | `TopComb.connGE_sigmaCx_zero` | proved | For an m×r chessboard, gives min(m,r,⌊(m+r+1)/3⌋)−2 connectivity; this implies the printed (r−k−1)-connectivity for m=2r−k, 1≤k<r, the (r−2) bound when m≥2r−1, and the square-board (n−3) bound for n=3,4. |
| Theorem 2 (related Dold obstruction) | `TopComb.CellAction.isEmpty_equivariantMap_of_cellular` | proved-weaker | General finite-group Dold theorem with finite cellular free target; for the prime cyclic group and an equivariant finite cellular sphere target it gives the nonexistence statement. The original uses compact CW source and does not explicitly require a cellular target action. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.colored_tverberg_affine` | [Lean file](../../lib/TopComb/Tverberg/AffineColored.lean) | [Audit](../../lib/Audit/AffineColoredTverberg.lean) |
| `TopComb.colored_tverberg_two_mul` | [Lean file](../../lib/TopComb/ColoredTverberg/Bertrand.lean) | [Audit](../../lib/Audit/ColoredTverberg.lean) |
| `UsingBorsukUlam.theorem_6_8_2` | [Lean file](../../books/using-borsuk-ulam/UsingBorsukUlam/Chapter6.lean) | [Audit](../../books/using-borsuk-ulam/AuditChapter6.lean) |
| `TopComb.connGE_sigmaCx_zero` | [Lean file](../../lib/TopComb/Combinatorics/Chessboard/Connectivity.lean) | [Audit](../../lib/Audit/Connectivity.lean) |
| `TopComb.CellAction.isEmpty_equivariantMap_of_cellular` | [Lean file](../../lib/TopComb/CellAction/GIndex.lean) | [Audit](../../lib/Audit/CellAction.lean) |

## Differences from the paper

The bound is smaller and valid for all r≥2, with the conclusion for general continuous maps in the
second declaration.

Chessboard connectivity is substantially stronger than the 1992 bounds; the Dold-style theorem uses
a finite cellular model.

Compared with Matoušek's restatement (§6.8): the library forms need classes of at least 2r−2
vertices (instead of 2r−1) and any r ≥ 2 (instead of prime r); the affine form allows d = 0, and the
topological form gives r nonempty, pairwise disjoint rainbow faces whose images have a common point.


## Not formalized

- Proposition 3 concerns the bound on total number N(r,d) under individual classes each of size at
  least r and a separate connectivity hypothesis; no direct corresponding declaration mapped.
- Halving-hyperplane consequence and deleted-product/alternative configuration-space analysis not
  mapped.

## Sources consulted

- https://www.sciencedirect.com/science/article/pii/009731659290028S (publisher abstract)
- https://arxiv.org/pdf/0910.4987 (Blagojević–Matschke–Ziegler §1 identifies the 1992 result)
- https://www.academia.edu/122220134/The_colored_Tverbergs_problem_and_complexes_of_injective_functions
  (original article OCR, Theorems 1–3 and Propositions 1–3)
- J. Matoušek, Using the Borsuk–Ulam Theorem, §6.8, Theorems 6.8.1 and 6.8.2 (restated forms,
  attributed to Živaljević and Vrećica)
